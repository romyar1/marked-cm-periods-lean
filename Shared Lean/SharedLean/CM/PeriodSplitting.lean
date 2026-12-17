import SharedLean.CM.PeriodLinear
import SharedLean.CM.PeriodSpan

/-!
# A summand of multiplicity one in an induced CM lattice

The summand is cut out by a vector with no vanishing coordinate.
The smaller lattice is the full inverse image, so the retraction is
integral on the whole of the ambient lattice.
-/
noncomputable section
open Module NumberField Submodule
open scoped Classical
namespace SharedLean.CM
variable {I J : Type*}

structure PeriodSummand (r : J → I) (Δ : Submodule ℤ (I → ℂ)) (Λ : Submodule ℤ (J → ℂ)) where
  f : (I → ℂ) →ₗ[ℂ] (J → ℂ)
  g : (J → ℂ) →ₗ[ℂ] (I → ℂ)
  left : g.comp f = LinearMap.id
  into : ∀ z ∈ Δ, f z ∈ Λ
  back : ∀ z ∈ Λ, g z ∈ Δ
  forward : ∀ (d : I → ℂ) z, f (d * z) = (d ∘ r) * f z
  reverse : ∀ (d : I → ℂ) z, g ((d ∘ r) * z) = d * g z

namespace PeriodSummand
variable {r : J → I} {Δ : Submodule ℤ (I → ℂ)} {Λ : Submodule ℤ (J → ℂ)}
    (P : PeriodSummand r Δ Λ)

theorem retract (z) : P.g (P.f z) = z := LinearMap.congr_fun P.left z

theorem image_iff (z) : P.f z ∈ Λ ↔ z ∈ Δ :=
  ⟨fun hz => P.retract z ▸ P.back _ hz,P.into z⟩

variable [Fintype I]

include P in
theorem discrete [DiscreteTopology Λ] : DiscreteTopology Δ := by
  have eq : Δ = Λ.comap (P.f.restrictScalars ℤ) := Submodule.ext fun z => (P.image_iff z).symm
  have hi : Function.Injective P.f := Function.LeftInverse.injective P.retract
  exact eq.symm ▸ discrete_comap_periods P.f hi Λ

variable [Fintype J]
include P in
omit [Fintype I] in
theorem span_top [DiscreteTopology Λ] [IsZLattice ℝ Λ] :
    span ℝ (Δ : Set (I → ℂ)) = ⊤ := by
  have incl : map (P.g.restrictScalars ℝ) (span ℝ (Λ : Set (J → ℂ))) ≤
      span ℝ (Δ : Set (I → ℂ)) := by
    rw [map_span]
    exact span_mono (Set.image_subset_iff.mpr (fun _ hz => P.back _ hz))
  rw [IsZLattice.span_top,Submodule.map_top] at incl
  have surj : Function.Surjective (P.g.restrictScalars ℝ) := fun x => ⟨P.f x,P.retract x⟩
  rw [LinearMap.range_eq_top.mpr surj] at incl
  exact top_unique incl

end PeriodSummand

variable {E : Type*} [Field E] [NumberField E] [Fintype I] [Fintype J]
    {Λ : Submodule ℤ (J → ℂ)} [DiscreteTopology Λ] [IsZLattice ℝ Λ]

theorem exists_period_summand (τ : I → E →ₐ[ℚ] ℂ) (hd : 2 * Fintype.card I = finrank ℚ E)
    (r : J → I) (hr : Function.Surjective r) (hΛ : StablePeriods (τ ∘ r) Λ)
    {v : J → ℂ} (hv : v ∈ Λ) (hne : ∀ j, v j ≠ 0) :
    ∃ Δ : Submodule ℤ (I → ℂ), Nonempty (PeriodSummand r Δ Λ) := by
  let f : (I → ℂ) →ₗ[ℂ] (J → ℂ) :=
    { toFun := fun x => (x ∘ r) * v
      map_add' := fun x y => add_mul (x ∘ r) (y ∘ r) v
      map_smul' := fun c x => smul_mul_assoc c (x ∘ r) v }
  have hi : Function.Injective f := by
    intro x y e
    funext i
    obtain ⟨j,rfl⟩ := hr i
    exact mul_right_cancel₀ (hne j) (congrFun e j)
  have forward (d x : I → ℂ) : f (d * x) = (d ∘ r) * f x := mul_assoc _ _ _
  let Δ := Λ.comap (f.restrictScalars ℤ)
  have : DiscreteTopology Δ := discrete_comap_periods f hi Λ
  have stable : StablePeriods τ Δ := by
    intro a x hx
    change f (coords τ a * x) ∈ Λ
    rw [forward]
    exact hΛ a (f x) hx
  have ho (a : 𝓞 E) : coords τ a ∈ Δ := hΛ a v hv
  have sp := coords_span τ hd Δ ho
  have full : span ℝ (Δ : Set (I → ℂ)) = ⊤ := top_unique (sp ▸
    (span_mono (Set.range_subset_iff.mpr ho) :
      span ℝ (Set.range fun a : 𝓞 E => coords τ a) ≤ span ℝ (Δ : Set (I → ℂ))))
  obtain ⟨g,hg,back,comm⟩ := stable.linear_retract hΛ f hi (fun _ => Iff.rfl)
    (fun z a => forward (coords τ a) z) r (fun _ => rfl) sp full
  exact ⟨Δ,⟨⟨f,g,hg,fun _ h => h,back,forward,comm⟩⟩⟩

end SharedLean.CM
