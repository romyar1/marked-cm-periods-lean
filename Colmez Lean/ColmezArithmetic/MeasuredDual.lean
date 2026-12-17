import ColmezArithmetic.MeasuredOrder
import ColmezArithmetic.MeasuredLocal

/-!
# Denominators in the full split order and its dual

The order is the lattice paired with its scalar dual by evaluation.
We test integrality of a dual vector on the whole order, and integrality
of an opposite vector by membership in the order itself. Both tests
are independent of the choice of cyclic generator in each local ring.
-/

noncomputable section
open NumberField New.Colmez
open scoped Classical
namespace Colmez.Measured
variable {E K L ι : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    [Field L] [NumberField L] [DecidableEq ι] [Fintype ι]
    {M : Submodule (𝓞 L) (ι → L)}

def integralAt (φ : K →ₐ[ℚ] L) (P : Ideal (𝓞 L)) (v : (E →ₐ[ℚ] K) → L) : Prop :=
  ∃ s : 𝓞 L, s ∉ P ∧ ∃ r ∈ order E φ, ∀ ρ, (r ρ : L) = (s : L) * v ρ

def dualIntegralAt (φ : K →ₐ[ℚ] L) (P : Ideal (𝓞 L))
    (f : ((E →ₐ[ℚ] K) → L) →ₗ[L] L) : Prop :=
  ∃ s : 𝓞 L, s ∉ P ∧ ∀ r : order E φ,
    (s : L) * f (fun ρ => (r.val ρ : L)) ∈ (algebraMap (𝓞 L) L).range

variable (τ : ι → E →ₐ[ℚ] K) (φ : K →ₐ[ℚ] L) {P : Ideal (𝓞 L)}
    (F : LocalFrame (fun j => φ.comp (τ j)) M P)

omit [Fintype ι] in
theorem dual_local (hp : P.IsPrime) (hM : CyclicFrame (fun j => φ.comp (τ j)) M)
    (i : ι) (a : 𝓞 L) :
    dualIntegralAt φ P ((a : L) • lifted τ F.m i) ↔
      ∃ s : 𝓞 L, s ∉ P ∧ s * a ∈ differentialDenom M i := by
  constructor
  · rintro ⟨s,hs,h⟩
    refine ⟨s * F.s,hp.mul_notMem hs F.unit,?_⟩
    intro v hv
    obtain ⟨r,hr⟩ := orbit_covers τ φ F hM ⟨v,hv⟩
    have hh := h r
    rw [LinearMap.smul_apply,smul_eq_mul,lifted_orbit τ φ F hM,hr] at hh
    change (s : L) * ((a : L) * ((F.s : L) * v i)) ∈ _ at hh
    change (s : L) * (F.s : L) * (a : L) * v i ∈ _
    convert hh using 1
    ring
  · rintro ⟨s,hs,h⟩
    refine ⟨s,hs,fun r => ?_⟩
    rw [LinearMap.smul_apply,smul_eq_mul,lifted_orbit τ φ F hM,← mul_assoc]
    exact h _ (orbitMap τ φ F hM r).property

variable [IsGalois ℚ K]

omit [Fintype ι] [DecidableEq ι] in
theorem integral_axis_iff (ρ : E →ₐ[ℚ] K) (t : L) :
    integralAt φ P (Pi.single ρ t) ↔
    ∃ s : 𝓞 L, s ∉ P ∧ ∃ y ∈ (fullIdeal ρ).map (integralLabel φ), (y : L) = (s : L) * t := by
  constructor
  · rintro ⟨s,hs,r,hr,he⟩
    refine ⟨s,hs,r ρ,(order_axis φ ρ _).mp ?_,?_⟩
    · suffices Pi.single ρ (r ρ) = r by rwa [this]
      funext j
      by_cases hj : j = ρ
      · subst j
        exact Pi.single_eq_same _ _
      have hz := he j
      rw [Pi.single_eq_of_ne hj,mul_zero] at hz
      rw [Pi.single_eq_of_ne hj]
      exact RingOfIntegers.coe_injective ((map_zero _).trans hz.symm)
    · simpa only [Pi.single_eq_same] using he ρ
  · rintro ⟨s,hs,y,hy,he⟩
    refine ⟨s,hs,Pi.single ρ y,(order_axis φ ρ _).mpr hy,fun j => ?_⟩
    by_cases hj : j = ρ
    · subst j
      rwa [Pi.single_eq_same,Pi.single_eq_same]
    rw [Pi.single_eq_of_ne hj,Pi.single_eq_of_ne hj,mul_zero]
    rfl

theorem opposite_iff (hp : P.IsPrime) (hτ : Function.Injective τ)
    (hM : CyclicFrame (fun j => φ.comp (τ j)) M) (hfg : M.FG) (i : ι) (a : 𝓞 L) :
    integralAt φ P ((a : L) • opposite τ F.m i) ↔
      ∃ s : 𝓞 L, s ∉ P ∧ s * a ∈ (projectedIdeal (Set.range τ) (τ i)).map (integralLabel φ) := by
  rw [opposite,← Pi.single_smul',smul_eq_mul,integral_axis_iff]
  simpa only [mul_assoc] using opposite_local F hp (label_comp_injective hτ φ) hM hfg i
    (full_factor τ φ hτ hM hfg i) a

def oppositeDenom (M : Submodule (𝓞 L) (ι → L)) (i : ι) : Ideal (𝓞 L) :=
  Ideal.span {a : 𝓞 L | ∀ P : Ideal (𝓞 L), P.IsMaximal →
    ∀ F : LocalFrame (fun j => φ.comp (τ j)) M P, integralAt φ P ((a : L) • opposite τ F.m i)}

theorem opposite_eq (hτ : Function.Injective τ)
    (hM : CyclicFrame (fun j => φ.comp (τ j)) M) (hfg : M.FG) (i : ι) :
    oppositeDenom τ φ M i = (projectedIdeal (Set.range τ) (τ i)).map (integralLabel φ) := by
  refine le_antisymm (Ideal.span_le.mpr ?_) (fun a ha => Ideal.subset_span ?_)
  · intro a ha
    apply mem_of_local
    intro P hp
    obtain ⟨G⟩ := local_frame hM hfg P hp
    exact (opposite_iff τ φ G hp.isPrime hτ hM hfg i a).mp (ha P hp G)
  · intro P hp G
    exact (opposite_iff τ φ G hp.isPrime hτ hM hfg i a).mpr
      ⟨1,hp.isPrime.one_notMem,by rwa [one_mul]⟩

end Colmez.Measured
