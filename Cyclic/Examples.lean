import Cyclic.Cone
namespace Cyclic
def edgeGap (a L x : ℝ) :=
  (L-1+x)*(L+a*x)*(L+a*(1-x)-x) - (L+(a-1)*x*(1-x))^3

theorem edge_expansion (a L x : ℝ) :
    let z := x*(1-x)
    let d := a-1
    edgeGap a L x = (1-3*z)*L*(d*L-a+d^2*z) - a*z*(a*(1-x)-x)-d^3*z^3 := by
  unfold edgeGap
  dsimp
  ring

theorem vertex_failure : edgeGap 2 2 (1/3) = -224/729 := by norm_num [edgeGap]
theorem lower_baseline : edgeGap 2 (2367554/1000000) (1525/4096) < 0 := by norm_num [edgeGap]
theorem lower_distortion :
    let x : ℝ := 29/128
    edgeGap 2 (2*((1576494/1000000)*x + (1-x))) x < 0 := by norm_num [edgeGap]

theorem center_hamiltonian (a c f y₁ y₂ y₃ : ℝ) (hs : y₁+y₂+y₃=1) :
    (-a*y₂+c*y₃) - (-c*y₁+f*y₂) = c - (a+c+f)*y₂ ∧
    (a*y₁-f*y₃) - (-c*y₁+f*y₂) = (a+c+f)*y₁ - f := by
  rw [show y₃ = 1-y₁-y₂ by linarith]
  constructor <;> ring
end Cyclic
