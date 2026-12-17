import ColmezArithmetic.GoodLinearRows

/-!
# The orbit of one integral differential and the projected cotangent spans
-/

noncomputable section
namespace Colmez.Local.Good

open New Finset Tate.LeadingCoefficient
open scoped Classical

variable {I T A : Type} [Fintype T] {p h : ℕ} [Fact p.Prime]

/-- The differential determined by a linear combination of smooth
parameters, expressed in the diagonal coordinates of the Lie algebra. -/
def differential (J : Matrix T I ℂ_[p]) : (T → valRingCp p) →ₗ[valRingCp p] (I → ℂ_[p]) where
  toFun c i := ∑ t, (c t : ℂ_[p]) * J t i
  map_add' a b := by ext; simp [add_mul,Finset.sum_add_distrib]
  map_smul' a b := by
    ext i
    change (∑ t, ((a : ℂ_[p]) * (b t : ℂ_[p])) * J t i) =
      (a : ℂ_[p]) * ∑ t, (b t : ℂ_[p]) * J t i
    simp only [mul_sum,mul_assoc]

/-- Cyclicity over the CM integers after extension of scalars to
the valuation ring. No local factors, characters or row bases occur. -/
def CyclicDifferential (J : Matrix T I ℂ_[p]) (α : A → I → ℂ_[p]) : Prop :=
  ∃ w : T → valRingCp p, ∀ t,
    J t ∈ Submodule.span (valRingCp p) (Set.range fun a => α a * differential J w)

theorem orbit_row {S : Finset I} {n : ℕ} {α : A → I → ℂ_[p]} {v y b : I → ℂ_[p]}
    (hc : ∀ a, ∃ c : Fin n → valRingCp p, ∀ i ∈ S,
      α a i = ∑ k, (c k : ℂ_[p]) * v i ^ k.val)
    (hb : b ∈ Submodule.span (valRingCp p) (Set.range fun a => α a * y)) :
    ∃ c : Fin n → valRingCp p, ∀ i ∈ S,
      b i = ∑ k, (c k : ℂ_[p]) * (v i ^ k.val * y i) := by
  induction hb using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨a,rfl⟩ := hz
    obtain ⟨c,hc⟩ := hc a
    refine ⟨c,fun i hi => ?_⟩
    change α a i * y i = _
    rw [hc i hi,sum_mul]
    simp only [mul_assoc]
  | zero => exact ⟨0,by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨c,hc⟩ := hx
    obtain ⟨d,hd⟩ := hy
    refine ⟨c+d,fun i hi => ?_⟩
    simp only [Pi.add_apply,hc i hi,hd i hi,Subring.coe_add,add_mul,sum_add_distrib]
  | smul a x _ hx =>
    obtain ⟨c,hc⟩ := hx
    refine ⟨a • c,fun i hi => ?_⟩
    change (a : ℂ_[p]) * x i = ∑ k, ((a : ℂ_[p]) * (c k : ℂ_[p])) * _
    rw [hc i hi,mul_sum]
    simp only [mul_assoc]

end Colmez.Local.Good
