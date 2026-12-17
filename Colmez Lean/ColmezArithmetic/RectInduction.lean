import ColmezArithmetic.RectCommon
import ColmezArithmetic.SeparationTraceFamilies

/-!
# Induction of a marked Hodge degree

Over a common field of definition the trace row and the adjoint column
compare the two marked degrees. At a chosen rational prime the difference
from the relative discriminant term is a normalized logarithm of a unit
at that prime. Varying the prime proves the exact identity.
-/

noncomputable section
open NumberField SharedLean.CM
open scoped Classical
namespace Colmez
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 270000

theorem compatible_induction (ω : Qbar →ₐ[ℚ] ℂ) : CompatibleInduction ω := by
  intro E K _ _ _ _ _ _ j S τ F M B A hB hA i k he
  let := F.incl.toAlgebra
  obtain ⟨σB,σA,P,P',Q,Q',hP,hQ,hdP,hdQ,r,hr,hres,pairs⟩ := M.trace_families B A hB hA
  have hk : r i = k :=
    label_comp_injective A.distinct M.incl ((hres i).symm.trans he)
  subst k
  have res (u v) (h : r v = r u) : (B.τ v).comp F.incl = (B.τ u).comp F.incl := by
    rw [hres,hres,h]
  have hx : 2 * (B.C.part B.D i - A.C.part A.D (r i)) -
      Real.log (rootDiscr F.L / rootDiscr E) = 0 := by
    apply Rect.eq_zero_of_atPrime
    intro p hp
    obtain ⟨f,u,γ,h⟩ := pairs p hp
    exact Rect.prime_of_frames F.incl (fun _ => rfl) B.τ B.distinct B.φ
      (fun _ _ => rfl) (fun j => A.φ.comp (A.τ j)) B.frame B.frame' A.frame A.frame'
      hP hQ hr res hp h hdP hdQ i
  linarith only [hx]

end Colmez
