import ColmezArithmetic.HodgeReduction
import SharedLean.CM.Reduction
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# From an integral Hodge summand to a cyclic frame

After clearing denominators away from the selected prime, the local
Hodge embedding has a left inverse up to multiplication by a scalar
outside that prime. Its retraction need not respect the CM action.
Only the inclusion is required to be equivariant.
-/
noncomputable section
open NumberField SharedLean.CM Module New.Colmez TensorProduct
open scoped Classical TensorProduct
namespace Colmez
attribute [local instance] Ideal.Quotient.field
variable {E L ι : Type} [Field E] [NumberField E] [Field L] [NumberField L]

section Specialize
variable (E : Type) [Field E] (R k : Type) [CommRing R] [Field k] [Algebra R k]

def deRhamSpecialization : DeRhamFiber E R →ₗ[R] DeRhamFiber E k :=
  AlgebraTensorModule.map (Algebra.linearMap R k) (LinearMap.id (R := ℤ) (M := 𝓞 E))

theorem deRham_baseChange : IsBaseChange k (deRhamSpecialization E R k) := by
  exact isBaseChange_tensorProduct_map (R := ℤ) (P := 𝓞 E) k (IsBaseChange.linearMap R k)

theorem deRham_equivariant (a : 𝓞 E) (y : DeRhamFiber E R) :
    deRhamAction E k a (deRhamSpecialization E R k y) =
      deRhamSpecialization E R k (deRhamAction E R a y) := by
  induction y using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | tmul x b =>
    change ((1 : k) ⊗ₜ[ℤ] a) * deRhamSpecialization E R k (x ⊗ₜ[ℤ] b) =
      deRhamSpecialization E R k
        (((1 : R) ⊗ₜ[ℤ] a) * (x ⊗ₜ[ℤ] b))
    unfold deRhamSpecialization
    rw [AlgebraTensorModule.map_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, one_mul, AlgebraTensorModule.map_tmul]
    rfl

end Specialize

variable (e : ι → E →ₐ[ℚ] L) (M : Submodule (𝓞 L) (ι → L)) (hs : StableLie e M)

/-- Integral form of the inclusion, with a possibly different
trivialization of the ambient module at each prime. -/
def IntegralHodge (hs : StableLie e M) : Prop :=
  ∀ (P : Ideal (𝓞 L)), P.IsMaximal →
    ∃ (f : Dual (𝓞 L) M →ₗ[𝓞 L] DeRhamFiber E (𝓞 L))
      (g : DeRhamFiber E (𝓞 L) →ₗ[𝓞 L] Dual (𝓞 L) M) (d : 𝓞 L), d ∉ P ∧
      (∀ ξ, g (f ξ) = d • ξ) ∧
      ∀ (a : 𝓞 E) (ξ : Dual (𝓞 L) M),
        f (ξ ∘ₗ latticeAction (fun i => integralLabel (e i)) M hs a) =
          deRhamAction E (𝓞 L) a (f ξ)

set_option synthInstance.maxHeartbeats 180000 in
set_option maxHeartbeats 1600000 in
theorem hodgeFibers_of_integral (hfg : M.FG) (h : IntegralHodge e M hs) :
    HodgeFibers e M hs := by
  have : Module.Finite (𝓞 L) M := Module.Finite.iff_fg.mpr hfg
  have : Module.FinitePresentation (𝓞 L) M := Module.finitePresentation_of_finite _ _
  have : Module.Projective (𝓞 L) M := Module.Flat.projective_of_finitePresentation
  intro P hp
  have hP := h P hp
  obtain ⟨f,g,d,hp',hl,hf⟩ := hP
  let k := 𝓞 L ⧸ P
  have hj := quotient_baseChange (M := M) P
  have hd := projective_dual_baseChange hj
  have hn : algebraMap (𝓞 L) (𝓞 L ⧸ P) d ≠ 0 :=
    mt Ideal.Quotient.eq_zero_iff_mem.mp hp'
  refine ⟨_,injective_lift_of_splitting hd (deRham_baseChange E (𝓞 L) k) f g hn hl,?_⟩
  intro a ξ
  let t := latticeAction (fun i => integralLabel (e i)) M hs a
  let T := quotAction (fun i => integralLabel (e i)) M hs P a
  exact intertwines_lift hd f t.dualMap (deRhamAction E (𝓞 L) a) T.dualMap
    (deRhamAction E k a) (hf a) (dual_intertwines hj t T (fun _ => rfl))
    (deRham_equivariant E (𝓞 L) k a) ξ

theorem frame_of_integral [DecidableEq ι] (hfg : M.FG) (h : IntegralHodge e M hs)
    (hp : ∀ (i : ι) (y : L), Pi.single i y ∈ M ↔ y ∈ (algebraMap (𝓞 L) L).range) :
    CyclicFrame e M :=
  frame_of_hodge e M hs hfg (hodgeFibers_of_integral e M hs hfg h) hp

end Colmez
