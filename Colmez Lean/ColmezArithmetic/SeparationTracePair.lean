import ColmezArithmetic.SeparationTraceData
import ColmezArithmetic.SeparationTraceEmbeddings

/-!
# Simultaneous trace and multiplication maps on the actual period lattices

Period coordinates turn each stable full lattice into a nonzero integral
ideal. The rescalings in the two directions cancel exactly on every matching
pair of entries. The Hermitian adjoints preserve the dual lattices.
-/
noncomputable section
open NumberField SharedLean.CM FractionalIdeal ERH.Colmez Matrix Finset
open scoped Classical Matrix nonZeroDivisors
namespace Colmez.TraceColumn

variable {m n : ℕ}

theorem row_surjective (r : Fin n → Fin m) (hr : Function.Surjective r)
    (f : Matrix (Fin m) (Fin n) ℂ) (hoff : ∀ i j, r i ≠ j → f j i = 0)
    (hne : ∀ i, f (r i) i ≠ 0) : Function.Surjective f.mulVec := by
  choose s hs using hr
  intro y
  refine ⟨∑ j, Pi.single (s j) (y j / f j (s j)),?_⟩
  funext j
  rw [mulVec_sum,Finset.sum_apply,sum_eq_single j]
  · change dotProduct (f j) _ = _
    rw [dotProduct_single]
    exact mul_div_cancel₀ _ (by simpa only [hs] using hne (s j))
  · intro k _ hk
    change dotProduct (f j) _ = _
    rw [dotProduct_single,hoff (s k) j (by rwa [hs]),zero_mul]
  · simp

variable {E B : Type} [Field E] [NumberField E] [Field B] [NumberField B]

theorem integral_period_basis (τ : Fin n → B →ₐ[ℚ] ℂ)
    (hτ : Function.Bijective (pairedEmbeddings τ)) {Λ : Submodule ℤ (Fin n → ℂ)}
    [DiscreteTopology Λ] [IsZLattice ℝ Λ] (h : StablePeriods τ Λ) :
    ∃ (v : Fin n → ℂ) (J : Ideal (𝓞 B)), J ≠ ⊥ ∧ PeriodBasis τ Λ v J := by
  obtain ⟨v,M,hv,hm,hle⟩ := (h.bases (size_of_paired τ hτ)).1
  obtain ⟨J,rfl⟩ := le_one_iff_exists_coeIdeal.mp hle
  exact ⟨v,J,coeIdeal_ne_zero.mp hm,hv⟩

variable [Algebra E B]

set_option maxHeartbeats 900000 in
theorem exists_pair (τ : Fin n → B →ₐ[ℚ] ℂ) (σ : Fin m → E →ₐ[ℚ] ℂ) (r : Fin n → Fin m)
    (hτ : Function.Bijective (pairedEmbeddings τ)) (hσ : Function.Bijective (pairedEmbeddings σ))
    (hres : ∀ i x, τ i (algebraMap E B x) = σ (r i) x)
    {Λ : Submodule ℤ (Fin n → ℂ)} {Δ : Submodule ℤ (Fin m → ℂ)}
    [DiscreteTopology Λ] [IsZLattice ℝ Λ] [DiscreteTopology Δ] [IsZLattice ℝ Δ]
    (hB : StablePeriods τ Λ) (hA : StablePeriods σ Δ) (p : ℕ) (hp : p.Prime) :
    ∃ (f : Matrix (Fin m) (Fin n) ℂ) (u : Matrix (Fin n) (Fin m) ℂ) (γ : B),
      Pair τ σ r Λ Δ p f u γ := by
  obtain ⟨v,J,hj,hv⟩ := integral_period_basis τ hτ hB
  obtain ⟨w,I,hi,hw⟩ := integral_period_basis σ hσ hA
  obtain ⟨α,β,ha,hb,hg⟩ := field_pair hi hj p hp
  have ht := fibre_trace τ σ r hτ hσ hres
  have hr : Function.Surjective r := fun j => (ht j).1
  let f : Matrix (Fin m) (Fin n) ℂ :=
    Matrix.of fun j i => if r i = j then τ i α * w j / v i else 0
  let u : Matrix (Fin n) (Fin m) ℂ :=
    Matrix.of fun i j => if r i = j then τ i β * v i / w j else 0
  have hf (i j) (he : r i ≠ j) : f j i = 0 := by simp [f,he]
  have hu (i j) (he : r i ≠ j) : u i j = 0 := by simp [u,he]
  have prod (i) : f (r i) i * u i (r i) = τ i (α * β) := by
    have hv' := hv.1 i
    have hw' := hw.1 (r i)
    simp only [f,u,of_apply,ite_true,map_mul]
    field_simp
  have hn (i) : f (r i) i * u i (r i) ≠ 0 := by
    rw [prod]
    exact (map_ne_zero_iff _ (τ i).injective).mpr hg.ne_zero
  have row (z) (hz : z ∈ Λ) : f *ᵥ z ∈ Δ := by
    obtain ⟨x,hx,rfl⟩ := (hv.2 _).mp hz
    refine (hw.2 _).mpr ⟨_,ha x hx,?_⟩
    funext j
    change σ j (Algebra.trace E B (α * x)) * w j = ∑ i, f j i * (τ i x * v i)
    rw [← (ht j).2,sum_mul,sum_filter]
    refine sum_congr rfl fun i _ => ?_
    by_cases e : r i = j
    · have hvi := hv.1 i
      simp only [e,ite_true,f,of_apply,map_mul]
      field_simp
    · simp [e,hf i j e]
  have column (z) (hz : z ∈ Δ) : u *ᵥ z ∈ Λ := by
    obtain ⟨x,hx,rfl⟩ := (hw.2 _).mp hz
    refine (hv.2 _).mpr ⟨_,hb x hx,?_⟩
    funext i
    change τ i (β * algebraMap E B x) * v i = ∑ j, u i j * (σ j x * w j)
    rw [sum_eq_single (r i)]
    · have hw' := hw.1 (r i)
      simp only [u,of_apply,ite_true,map_mul,hres]
      field_simp
    · intro j _ hj
      rw [hu i j (Ne.symm hj),zero_mul]
    · simp
  refine ⟨f,u,α*β,hg,row,column,adjoint_lattice _ row,adjoint_lattice _ column,hf,hu,
    prod,row_surjective r hr f hf (fun i => left_ne_zero_of_mul (hn i)),
    row_surjective r hr uᴴ ?_ ?_⟩
  · intro i j he
    rw [conjTranspose_apply,hu i j he,star_zero]
  · intro i
    rw [conjTranspose_apply,star_ne_zero]
    exact right_ne_zero_of_mul (hn i)

end Colmez.TraceColumn
