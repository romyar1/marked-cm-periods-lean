import ColmezArithmetic.SeparationExpansionNormalize
import ColmezArithmetic.SeparationExpansionArc

/-!
# Transition by integer multiplication

One section at level one determines simultaneous section readings
on all power models. The test section used in normalizing the lift
need only be nonzero at zero on one fibre.
-/
noncomputable section
open New New.Variety NumberField CategoryTheory AlgebraicGeometry CommRingCat
open scoped Classical
namespace Colmez.Vacuum
attribute [local instance] PowerBase.field PowerBase.number PowerBase.abelian PowerBase.integral
  PullbackModel.ring PullbackModel.arc PullbackModel.abelian

theorem multiplication_diagonal {E : Type} [Field E] [CMType E] (N : ℕ) (v : TorusSpace E) :
    multiplication E 1 (diagonal (N : 𝓞 E) v) = multiplication E N v := by
  have h : diagonal (N : 𝓞 E) v = N • v := by
    funext i
    simp [diagonal_apply,nsmul_eq_mul]
  rw [h]
  change (2 * 1 : ℕ) • (N • v) = (2 * N) • v
  rw [smul_smul,mul_one]

namespace PowerBase.FibreMap
variable {N : ℕ} {D : PowerBase 1} {D' : PowerBase N}
    {E : Type} [Field E] [CMType E] [WeilData E]
    {X : PullbackModel E 1 D.Sections D.J} {Y : PullbackModel E N D'.Sections D'.J}
    {b : D.FibreMap X} {b' : D'.FibreMap Y}
    {j : D.I} {k : D'.I} (V : b.LocalFrame j) (W : b'.LocalFrame k)
    {p : D'.A.left ⟶ D.A.left} {T : D.Sections → D'.Sections}

set_option maxHeartbeats 1100000 in
theorem LocalFrame.multiply [ModuleObj (𝓞 E) D'.A] (h : b.IdentitySquare b' p)
    (hact : b'.IntegralAction (fun a => a • 𝟙 D'.A))
    (hT : IsSectionLift D'.L D.L ((N • 𝟙 D'.A).left ≫ p) T)
    (hX : X.u.lattice = realLattice E Unit) (hY : Y.u.lattice = realLattice E Unit)
    (hv : V.factor 0 = 1) (hw : W.factor 0 = 1) (q₀ : D.Sections) (hn : X.read q₀ 0 ≠ 0)
    {q : D.Sections} {s : TorusSpace E → ℂ} (hr : X.read q = s ∘ multiplication E 1) :
    Y.read (adjustment ((N • 𝟙 D'.A).left ≫ p) T j k q₀ • T q) = s ∘ multiplication E N := by
  have ha := h.realizes hact (N : 𝓞 E)
  rw [Nat.cast_smul_eq_nsmul] at ha
  have he : (((N : 𝓞 E) : E)) * star (((N : 𝓞 E) : E)) = ((N ^ 2 : ℕ) : E) := by
    simp [pow_two]
  rw [V.normalized_lift W ha hT he hX hY hv hw q₀ hn q,hr]
  funext z
  simp only [Function.comp_apply,multiplication_diagonal]

end PowerBase.FibreMap
end Colmez.Vacuum
