#!/usr/bin/env python3
"""No third-party dependencies. Proof checks use rationals. Curves alone use binary64."""
import hashlib
import math
from fractions import Fraction as F
from itertools import product
from pathlib import Path

ROOT = Path(__file__).resolve().parent
def require(ok):
    if not ok:
        raise ArithmeticError("certificate failed")

def dot(x,y):
    return sum(a*b for a,b in zip(x,y,strict=True))

def mv(A,x):
    return tuple(dot(row,x) for row in A)

def normalize(x):
    return tuple(t/sum(x) for t in x)

def scale(A,t):
    return tuple(tuple(a*b for a,b in zip(row,t,strict=True)) for row in A)

def det(A):
    (a,b,c),(d,e,f),(g,h,i) = A
    return a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)

def equal(A):
    # Cross product of row differences, independent of the adjugate formula.
    x,y = [tuple(c-d for c,d in zip(row,A[2])) for row in A[:2]]
    return normalize(tuple(x[i-2]*y[i-1]-x[i-1]*y[i-2] for i in range(3)))

def diff(x,y):
    return tuple(a-b for a,b in zip(x,y))

def cases():
    counts = [0,0,0]
    ess = 0
    checked = 0
    for a,b,c,d,e,f in product(map(F,(1,2,3)),repeat=6):
        A = ((0,-b,c),(a,0,-d),(-e,f,0))
        D = det(A)
        require(D==a*c*f-b*d*e)
        counts[1+(D>0)-(D<0)] += 1
        p = equal(A)
        m = (d*f+c*f+b*d,d*e+c*e+a*c,a*f+b*e+a*b)
        require(p==normalize(m) and mv(A,p)==(D/sum(m),)*3)
        r,s,u = a-b,f-d,c-e
        if u>0 and 4*u*s>(s+u-r)**2:
            ess += 1
            require(D>0)
        J = ((f*c,b*c,b*d),(d*e,a*c,a*d),(e*f,b*e,a*f))
        H = ((a,-b,0),(0,f,-d),(-e,0,c))
        for h in ((F(1),)*3,(F(2),F(3),F(4)),(F(0),F(1),F(1)),(F(1),F(1),F(4))):
            t = mv(J,h)
            require(min(t)>0 and mv(H,t)==tuple(D*v for v in h))
            require(mv(J,mv(H,h))==tuple(D*v for v in h))
            B = scale(A,t)
            q = equal(B)
            require(normalize(tuple(q[i]*t[i] for i in range(3)))==p)
            for x in ((F(1,2),F(1,3),F(1,6)),(F(1,7),F(2,7),F(4,7))):
                raw = tuple(x[i]/t[i] for i in range(3))
                y = normalize(raw)
                v = diff(y,q)
                ax = mv(A,x)
                by = mv(B,y)
                require(ax==tuple(sum(raw)*k for k in by))
                rate = dot(v,ax)
                require(rate==sum(raw)*dot(v,mv(B,v)))
                require(rate==D*sum(raw)*sum(h[i]*v[i]*v[(i+1)%3] for i in range(3)))
                if h==(1,1,1):
                    require(rate==-D*sum(raw)*dot(v,v)/2)
                # Multiplicative step commutes with projection.
                updated = normalize(tuple(x[i]*(4+ax[i]) for i in range(3)))
                lhs = normalize(tuple(updated[i]/t[i] for i in range(3)))
                rhs = normalize(tuple(y[i]*(4*dot(t,y)+by[i]) for i in range(3)))
                require(lhs==rhs)
                checked += 1
    print(f"729 games, determinant (-,0,+) = {counts}, unscaled ESS = {ess}")
    print(f"{checked} exact projective rate and update checks")

def moments():
    count = 0
    for z in product(map(F,range(-3,4)), repeat=3):
        q = (F(1,6),F(1,3),F(1,2))
        m,u,v,w = [dot(q,[x**j for x in z]) for j in range(1,5)]
        V = u-m*m
        P = m**4-6*m*m*u+3*u*u+8*m*v-6*w
        R = [3*(2*m*d+F(4,3)*(d*d-V))**2+F(2,3)*d**4+F(7,3)*V**2 for d in (x-m for x in z)]
        require(P==-dot(q,R) and (P<0)==(len(set(z))>1))
        count += 1
    print(f"{count} exact fourth derivative identities, including equality controls")

def poly(x,L,a=F(2)):
    z = x*(1-x)
    d = a-1
    P = (L-1+x)*(L+a*x)*(L+a*(1-x)-x)-(L+d*z)**3
    require(P==(1-3*z)*L*(d*L-a)+d*d*z*(1-3*z)*L-a*z*(a*(1-x)-x)-d**3*z**3)
    return P

def edge(x,L,s,i):
    t = (s,s,F(1))
    return poly(x,L*(x*t[i]+(1-x)*t[(i+1)%3]))

def bernstein(fn):
    # Solve the exact interpolation system at 0,1/6,...,1.
    rows = []
    for i in range(7):
        x = F(i,6)
        rows.append([math.comb(6,j)*x**j*(1-x)**(6-j) for j in range(7)]+[fn(x)])
    for i in range(7):
        p = rows[i][i]
        require(p!=0)
        rows[i] = [x/p for x in rows[i]]
        for j in range(7):
            if j!=i:
                rows[j] = [x-rows[j][i]*y for x,y in zip(rows[j],rows[i])]
    return [row[-1] for row in rows]

def certify(b,lo=F(0),hi=F(1),depth=0):
    if min(b)>=0:
        return 1,None
    if b[0]<0 or b[-1]<0:
        return 0,lo if b[0]<0 else hi
    require(depth<80)
    left,right = [b[0]],[b[-1]]
    while len(b)>1:
        b = [(x+y)/2 for x,y in zip(b,b[1:])]
        left.append(b[0])
        right.append(b[-1])
    mid = (lo+hi)/2
    n,x = certify(left,lo,mid,depth+1)
    if x is not None:
        return 0,x
    k,x = certify(right[::-1],mid,hi,depth+1)
    return n+k,x

def test(L,s):
    leaves = 0
    for i in range(3):
        fn = lambda x: edge(x,L,s,i)
        k,x = certify(bernstein(fn))
        if x is not None:
            require(fn(x)<0)
            return False,(i+1,x,fn(x))
        leaves += k
    return True,leaves

def isolate(name,a,b,fn):
    require(not fn(a)[0] and fn(b)[0])
    while b-a>1:
        mid = (a+b)//2
        if fn(mid)[0]:
            b = mid
        else:
            a = mid
    i,x,val = fn(a)[1]
    print(f"{name} in ({a}/1000000, {b}/1000000], upper certificate {fn(b)[1]} leaves")
    print(f"  lower failure edge {i}, x={x}, P={val}")

def bounds():
    isolate("circulant baseline",2000000,3000000,lambda n:test(F(n,10**6),F(1)))
    isolate("distortion at baseline 2",1000000,2000000,lambda n:test(F(2),F(n,10**6)))
    require(poly(F(1,3),F(2))<0 and test(F(2),F(2))[0])
    for a in (F(11,10),F(101,100),F(3)):
        for i in range(21):
            poly(F(i,20),a/(a-1)+F(1,4),a)

def portrait():
    # Hand-written vector PDF with no timestamps, random IDs, fonts or imported artwork.
    out = []
    def trace(points,col,width,close=False,fill=False):
        cmd = f"{col} {'rg' if fill else 'RG'} {width} w "
        cmd += ' '.join(f'{x:.4f} {y:.4f} '+('l' if i else 'm') for i,(x,y) in enumerate(points))
        out.append(cmd+(' h' if close else '')+(' f' if fill else ' S'))
    def disk(x,y,r,col):
        trace([(x+r*math.cos(i*math.pi/12),y+r*math.sin(i*math.pi/12)) for i in range(24)],col,0,True,True)
    def soft(u,v):
        m = max(0,u,v)
        return normalize((math.exp(u-m),math.exp(v-m),math.exp(-m)))
    for j,(a,colour,duration) in enumerate([(1.6,'0.01 0.40 0.37',17),(1,'0.16 0.32 0.63',14),(.6,'0.76 0.26 0.10',24)]):
        def xy(x):
            return (8+210*j+194*(x[1]+x[2]/2),6+168*x[2])
        def velocity(uv):
            x,y,z = soft(*uv)
            f = (-2*y+3*a*z,a*x-3*z,-x+2*a*y)
            return f[0]-f[2],f[1]-f[2]
        def add(p,k,h):
            return (p[0]+h*k[0],p[1]+h*k[1])
        def step(p,h):
            k = velocity(p)
            l = velocity(add(p,k,h/2))
            m = velocity(add(p,l,h/2))
            n = velocity(add(p,m,h))
            return tuple(p[i]+h*(k[i]+2*l[i]+2*m[i]+n[i])/6 for i in (0,1))
        corners = [xy(x) for x in ((1,0,0),(0,1,0),(0,0,1))]
        trace(corners,'0.973 0.98 0.985',0,True,True)
        for i in range(1,5):
            b = i/5
            for k in range(3):
                u = [b,1-b,0]
                v = [b,0,1-b]
                trace([xy(u[k:]+u[:k]),xy(v[k:]+v[:k])],'0.825 0.865 0.89',.38)
        trace(corners,'0.19 0.26 0.35',.8,True)
        for k in range(3):
            p,q = corners[k],corners[(k+1)%3]
            X,Y = (p[0]+q[0])/2,(p[1]+q[1])/2
            dx,dy = (q[0]-p[0])/194,(q[1]-p[1])/194
            trace([(X+4*dx,Y+4*dy),(X-3*dx-2*dy,Y-3*dy+2*dx),(X-3*dx+2*dy,Y-3*dy-2*dx)],'0.19 0.26 0.35',0,True,True)
        for x0 in ([(.16,.23,.61),(.32,.31,.37)] if j==1 else [(.16,.23,.61)] if j==0 else [(.41,.32,.27)]):
            p = (math.log(x0[0]/x0[2]),math.log(x0[1]/x0[2]))
            path = []
            for k in range(duration*100):
                if k%3==0:
                    path.append(xy(soft(*p)))
                p = step(p,.01)
            trace(path,colour,1.15)
            disk(*path[0],2.45,colour)
        disk(*xy((6/11,3/11,2/11)),2.5,'0.08 0.12 0.19')
    data = ('1 J 1 j\n'+'\n'.join(out)+'\n').encode('ascii')
    objs = [b'<< /Type /Catalog /Pages 2 0 R >>',b'<< /Type /Pages /Count 1 /Kids [3 0 R] >>',
        b'<< /Type /Page /Parent 2 0 R /MediaBox [0 0 630 181] /Resources << >> /Contents 4 0 R >>',
        b'<< /Length %d >>\nstream\n'%len(data)+data+b'endstream']
    pdf = bytearray(b'%PDF-1.4\n')
    pos = []
    for i,obj in enumerate(objs,1):
        pos.append(len(pdf))
        pdf += b'%d 0 obj\n'%i+obj+b'\nendobj\n'
    offset = len(pdf)
    pdf += b'xref\n0 5\n0000000000 65535 f \n'
    for p in pos:
        pdf += b'%010d 00000 n \n'%p
    pdf += b'trailer\n<< /Size 5 /Root 1 0 R >>\nstartxref\n%d\n%%%%EOF\n'%offset
    (ROOT/'portraits.pdf').write_bytes(pdf)
    print("portraits.pdf sha256", hashlib.sha256(pdf).hexdigest())

if __name__=='__main__':
    cases()
    moments()
    bounds()
    portrait()
    print("PASS")
