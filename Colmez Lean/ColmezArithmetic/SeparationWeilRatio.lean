import ColmezArithmetic.SeparationWeilSaturated
import ColmezArithmetic.SeparationIntegralDensity
import Lib.General.Algebra.CountableOrbitDescent

/-!
# Rational descent for proportional sections

A common complex ratio on one fibre is fixed by every automorphism
over the number field. Density then clears the denominator on the
entire abelian scheme.
-/
noncomputable section
open New New.Arakelov New.Space New.Variety NumberField CategoryTheory AlgebraicGeometry CommRingCat
open scoped Classical
namespace Colmez.Vacuum.SectionLine
variable {L : Type} [Field L] [NumberField L] {A : Over (Spec (of (𝓞 L)))}
    [IsAbelianScheme A] {I : Type} (M : LineBundle A.left I) (σ : L →+* ℂ)

local notation "Points" => (Over.mk (complexBase σ) ⟶ A)
local notation "Sections" => M.H0 (𝓞 L)

theorem separating :
    IsSeparatingFamily (fun p : Points => p.left) := by
  let f := σ.comp (algebraMap (𝓞 L) L)
  have hi : Function.Injective f := σ.injective.comp (FaithfulSMul.algebraMap_injective _ _)
  have hb : IsDenseFamily (fun _ : Unit => complexBase σ) := by
    have hd : DenseRange (complexBase σ) := (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).2
      (by change RingHom.ker f ≤ _; rw [(RingHom.injective_iff_ker_eq_bot f).1 hi]; exact bot_le)
    apply Dense.mono _ hd
    rintro _ ⟨t,rfl⟩
    exact ⟨(),congrArg (complexBase σ) (Subsingleton.elim _ _)⟩
  exact ⟨GeometricallyReduced.isReduced_of_flat_of_isLocallyNoetherian A.hom,
    hb.of_fibres A.hom fun _ y hy => ⟨Over.homMk y hy,rfl⟩⟩

variable {M}

theorem nonzero (s : Sections) (hs : s ≠ 0) :
    ∃ (p : Points) (i : I), LandsIn p.left (M.opens i) ∧ s.val i (of ℂ) p.left ≠ 0 := by
  by_contra! h
  apply hs
  exact H0_ext fun {i} hr ht => (separating (A := A) σ).pointFn_ext hr ht fun p hi => h p i hi

omit [NumberField L] [IsAbelianScheme A] in
theorem scalar (s : Sections) (a : 𝓞 L) (p : Points) (i : I) :
    (a • s).val i (of ℂ) p.left = σ (a : L) * s.val i (of ℂ) p.left := by
  change (Spec.preimage (p.left ≫ A.hom)).hom a * _ = _
  have he : p.left ≫ A.hom = Spec.map (ofHom (σ.comp (algebraMap (𝓞 L) L))) := Over.w p
  rw [he,Spec.preimage_map]
  rfl

include σ in
theorem cancel (d : 𝓞 L) (hd : d ≠ 0) :
    Function.Injective (fun s : Sections => d • s) := by
  intro s t he
  refine H0_ext fun {i} hr ht => (separating (A := A) σ).pointFn_ext hr ht ?_
  intro p _
  have h := congrArg (fun v : M.H0 (𝓞 L) => v.val i (of ℂ) p.left) he
  change (d • s).val i (of ℂ) p.left = (d • t).val i (of ℂ) p.left at h
  rw [scalar σ,scalar σ] at h
  exact mul_left_cancel₀ ((map_ne_zero σ).mpr
    (show (d : L) ≠ 0 from fun e => hd (RingOfIntegers.ext e))) h

def Proportional (s t : Sections) (c : ℂ) : Prop :=
  ∀ (p : Points) (i : I), LandsIn p.left (M.opens i) →
    t.val i (of ℂ) p.left = c * s.val i (of ℂ) p.left

variable {σ}
set_option maxHeartbeats 900000 in
theorem Proportional.descend {s t : Sections} {c : ℂ} (h : Proportional σ s t c) (hs : s ≠ 0) :
    ∃ a : L, σ a = c := by
  let _ := σ.toAlgebra
  apply CountableOrbit.mem_range_of_forall_apply_eq (K := L)
  intro ρ
  obtain ⟨p,i,hi,hne⟩ := nonzero σ s hs
  let f := ofHom (ρ : ℂ →+* ℂ)
  have w : Spec.map f ≫ p.left ≫ A.hom = complexBase σ := by
    rw [Over.w p]
    change Spec.map f ≫ complexBase σ = complexBase σ
    rw [complexBase,← Spec.map_comp]
    congr 1
    ext r
    exact ρ.commutes (r : L)
  let q : Points := Over.homMk (Spec.map f ≫ p.left) (by rw [Category.assoc]; exact w)
  have he := h q i (hi.comp _)
  change t.val i (of ℂ) (Spec.map f ≫ p.left) = c * s.val i (of ℂ) (Spec.map f ≫ p.left) at he
  rw [t.property.1.1 _ f _ hi,s.property.1.1 _ f _ hi,h _ _ hi] at he
  change ρ (c * _) = c * ρ _ at he
  rw [map_mul] at he
  exact mul_right_cancel₀ ((map_ne_zero ρ).mpr hne) he

theorem Proportional.clear {s t : Sections} {c : ℂ} (h : Proportional σ s t c) (hs : s ≠ 0) :
    ∃ d a : 𝓞 L, d ≠ 0 ∧ d • t = a • s := by
  obtain ⟨b,rfl⟩ := h.descend hs
  obtain ⟨a,d,hd,rfl⟩ := IsFractionRing.div_surjective (𝓞 L) b
  have hd := nonZeroDivisors.ne_zero hd
  refine ⟨d,a,hd,H0_ext fun {i} hr ht => (separating (A := A) σ).pointFn_ext hr ht ?_⟩
  intro p hi
  rw [scalar σ,scalar σ,h _ _ hi,← mul_assoc,← map_mul]
  have hd' : (d : L) ≠ 0 := fun he => hd (RingOfIntegers.ext he)
  change σ ((d : L) * ((a : L) / d)) * _ = _
  rw [mul_div_cancel₀ _ hd']

end Colmez.Vacuum.SectionLine
