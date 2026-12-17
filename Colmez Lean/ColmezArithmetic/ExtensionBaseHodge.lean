import ColmezArithmetic.ExtensionBaseLattice
import ColmezArithmetic.DeRhamLine

/-!
# Scalar extension of the integral Hodge inclusion

A local splitting up to a multiplier remains a splitting after extending
the integers. A multiplier outside the lower prime stays outside each
prime above it. The two Hodge lattices need no chosen global bases.
-/
noncomputable section
open New New.Colmez NumberField Module SharedLean.CM TensorProduct
open scoped Classical TensorProduct
namespace Colmez.HodgeChart
section
variable (E : Type) [Field E] (R S : Type) [CommRing R] [CommRing S] [Algebra R S]

def extendDeRham : DeRhamFiber E R →ₗ[R] DeRhamFiber E S :=
  AlgebraTensorModule.map (Algebra.linearMap R S) (LinearMap.id (R := ℤ) (M := 𝓞 E))

theorem extendDeRham_baseChange : IsBaseChange S (extendDeRham E R S) :=
  isBaseChange_tensorProduct_map (R := ℤ) (P := 𝓞 E) S (IsBaseChange.linearMap R S)

theorem extendDeRham_equivariant (a : 𝓞 E) (y : DeRhamFiber E R) :
    deRhamAction E S a (extendDeRham E R S y) =
      extendDeRham E R S (deRhamAction E R a y) := by
  induction y using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | tmul x b =>
    change ((1 : S) ⊗ₜ[ℤ] a) * extendDeRham E R S (x ⊗ₜ[ℤ] b) =
      extendDeRham E R S (((1 : R) ⊗ₜ[ℤ] a) * (x ⊗ₜ[ℤ] b))
    unfold extendDeRham
    rw [AlgebraTensorModule.map_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, one_mul, AlgebraTensorModule.map_tmul]
    rfl

end

section
variable {R S M N V W : Type} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [AddCommGroup V] [Module R V] [Module S V] [IsScalarTower R S V]
    [AddCommGroup W] [Module R W] [Module S W] [IsScalarTower R S W]
    {j : M →ₗ[R] V} {u : N →ₗ[R] W}

theorem extend_splitting (h : IsBaseChange S j) (hu : IsBaseChange S u)
    (f : M →ₗ[R] N) (g : N →ₗ[R] M) (d : R) (hs : ∀ x, g (f x) = d • x) (v : V) :
    hu.lift (j ∘ₗ g) (h.lift (u ∘ₗ f) v) = algebraMap R S d • v := by
  suffices hu.lift (j ∘ₗ g) ∘ₗ h.lift (u ∘ₗ f) = algebraMap R S d • LinearMap.id from
    LinearMap.congr_fun this v
  apply h.algHom_ext
  intro x
  simp only [LinearMap.comp_apply,h.lift_eq,hu.lift_eq,hs,map_smul,
    LinearMap.smul_apply,LinearMap.id_apply,algebraMap_smul]

theorem extend_intertwines (h : IsBaseChange S j) (f : M →ₗ[R] N)
    (a : End R M) (b : End R N) (A : End S V) (B : End S W)
    (he : ∀ x, f (a x) = b (f x)) (ha : ∀ x, A (j x) = j (a x))
    (hb : ∀ y, B (u y) = u (b y)) (v : V) :
    h.lift (u ∘ₗ f) (A v) = B (h.lift (u ∘ₗ f) v) := by
  suffices h.lift (u ∘ₗ f) ∘ₗ A = B ∘ₗ h.lift (u ∘ₗ f) from LinearMap.congr_fun this v
  apply h.algHom_ext
  intro x
  simp only [LinearMap.comp_apply,ha,h.lift_eq,hb,he]

theorem extend_dual (h : IsBaseChange S j) (a : End R M) (A : End S V)
    (ha : ∀ x, A (j x) = j (a x)) (ξ : Dual R M) :
    A.dualMap (h.toDual ξ) = h.toDual (a.dualMap ξ) := by
  apply h.algHom_ext
  intro x
  change h.toDual ξ (A (j x)) = _
  rw [ha,h.toDual_comp_apply,h.toDual_comp_apply]
  rfl

end

variable {E L T : Type} [Field E] [NumberField E] [Field L] [NumberField L]
  [Field T] [NumberField T] [Algebra L T] {n : ℕ}
  (C : HodgeChart L n) (φ : L →ₐ[ℚ] T) (hφ : φ.toRingHom = algebraMap L T)
  {e : Fin n → E →ₐ[ℚ] L} {hs : StableLie e C.lattice}

include hφ in
set_option synthInstance.maxHeartbeats 180000 in
set_option maxHeartbeats 1400000 in
theorem extend_hodge (h : IntegralHodge e C.lattice hs)
    (hs' : StableLie (fun i => φ.comp (e i)) (C.extend T).lattice) :
    IntegralHodge _ (C.extend T).lattice hs' := by
  have : Module.Finite (𝓞 L) C.lattice := Module.Finite.iff_fg.mpr C.fg
  have : Module.FinitePresentation (𝓞 L) C.lattice := Module.finitePresentation_of_finite _ _
  have : Module.Projective (𝓞 L) C.lattice := Module.Flat.projective_of_finitePresentation
  intro P hp
  let Q := P.comap (algebraMap (𝓞 L) (𝓞 T))
  have hq : Q.IsMaximal := Ideal.isMaximal_under_of_isIntegral_of_isMaximal (R := 𝓞 L) P
  obtain ⟨f,g,d,hd,hl,hf⟩ := h Q hq
  have hj := C.lattice_baseChange T
  have hu := extendDeRham_baseChange E (𝓞 L) (𝓞 T)
  have ht := projective_dual_baseChange hj
  refine ⟨_,_,_,hd,extend_splitting ht hu f g d hl,?_⟩
  intro a ξ
  let t := latticeAction (fun i => integralLabel (e i)) C.lattice hs a
  let t' := latticeAction (fun i => integralLabel (φ.comp (e i))) (C.extend T).lattice hs' a
  have he (x) : t' (C.latticeMap T x) = C.latticeMap T (t x) := by
    refine Subtype.ext (funext fun i => ?_)
    change φ (e i a) * algebraMap L T (x.val i) = algebraMap L T (e i a * x.val i)
    rw [map_mul,show φ (e i a) = algebraMap L T (e i a) from DFunLike.congr_fun hφ _]
  exact extend_intertwines ht f t.dualMap (deRhamAction E (𝓞 L) a) t'.dualMap
    (deRhamAction E (𝓞 T) a) (hf a) (extend_dual hj t t' he)
    (extendDeRham_equivariant E (𝓞 L) (𝓞 T) a) ξ

end Colmez.HodgeChart
