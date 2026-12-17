import ColmezArithmetic.FixedBlocks
import ColmezArithmetic.OrdinaryColumns

/-!
# Theta translates on the fixed-prime disc

The theta comparison is in variables nZ. Multiplication by n prime
to p preserves the norm of each coefficient. An arbitrary smooth
integral factor is permitted, with no restriction on its origin.
-/

noncomputable section
namespace Colmez.Local.Fixed

open MvPowerSeries Finset New

variable {σ K A : Type} [DecidableEq A] [Fintype A] [NormedField K] [IsUltrametricDist K]
    {F : MvPowerSeries σ K} {b : σ → A} {τ : A} {u : σ → K} {t : K}

theorem Integral.pow (h : Integral F) (n : ℕ) : Integral (F ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact .one
  | succ n ih => rw [pow_succ]; exact ih.mul h

theorem Integral.prod {I : Type} [Fintype I] {f : I → MvPowerSeries σ K}
    (h : ∀ i, Integral (f i)) : Integral (∏ i, f i) := by
  classical
  induction (univ : Finset I) using Finset.induction_on with
  | empty => rw [prod_empty]; exact .one
  | @insert i S hi ih => rw [prod_insert hi]; exact (h i).mul ih

theorem Integral.sum {I : Type} [Fintype I] {f : I → MvPowerSeries σ K}
    (h : ∀ i, Integral (f i)) : Integral (∑ i, f i) := by
  intro d
  rw [map_sum]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one (fun i _ => h i d)

omit [IsUltrametricDist K] in
theorem Integral.constant {x : K} (h : ‖x‖ ≤ 1) : Integral (C x : MvPowerSeries σ K) := by
  classical
  intro d
  rw [coeff_C]
  split <;> simp [h]

variable {p : ℕ} [Fact p.Prime]

/-- The theta-group comparison at a prime-to-p displacement. -/
def Translated (b : σ → A) (τ : A) (t : ℂ_[p]) (F : MvPowerSeries σ ℂ_[p]) : Prop :=
  ∃ (n : ℕ) (U : MvPowerSeries σ ℂ_[p]) (f : MvPowerSeries σ (valRingCp p)),
    p.Coprime n ∧ Frame b τ U t ∧
    rescale (fun _ => (n : ℂ_[p])) F = U ^ (n ^ 2) * seriesToCp f

/-- A finite integral expansion in products of translated sections. -/
def Expansion (b : σ → A) (τ : A) (t : ℂ_[p]) (F : MvPowerSeries σ ℂ_[p]) : Prop :=
  ∃ (n k : ℕ) (w : Fin n → valRingCp p) (V : Fin n → Fin k → MvPowerSeries σ ℂ_[p]),
    F = ∑ i, C (w i : ℂ_[p]) * ∏ j, V i j ∧ ∀ i j, Translated b τ t (V i j)

variable {F : MvPowerSeries σ ℂ_[p]} {u : σ → ℂ_[p]} {t : ℂ_[p]}

theorem Translated.integral [DecidableEq σ] (h : Translated b τ t F)
    (ht : ‖t‖ ≤ ‖(p : ℂ_[p])‖) (hu : Bounded u) (hoff : ∀ v, b v ≠ τ → ‖u v‖ ≤ ‖t‖) :
    Integral (rescale u F) := by
  obtain ⟨n,U,f,hn,hU,he⟩ := h
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hu' := hU.integral p hp (norm_pos_iff.mpr (by exact_mod_cast hp.ne')) norm_p_lt_one ht hu hoff
  have hf : Integral (seriesToCp f) := by
    intro d
    simpa [seriesToCp] using (mem_valRingCp.mp (coeff d f).property)
  have hh := (hu'.pow (n ^ 2)).mul (hf.shrink hu)
  rw [← map_pow, ← map_mul, ← he, rescale_rescale, mul_comm, ← rescale_rescale] at hh
  intro d
  have hc := hh d
  rw [unit_rescale_norm (fun _ => hn.norm_natCast_eq_one ℂ_[p])] at hc
  exact hc

theorem Expansion.integral [DecidableEq σ] (h : Expansion b τ t F)
    (ht : ‖t‖ ≤ ‖(p : ℂ_[p])‖) (hu : Bounded u) (hoff : ∀ v, b v ≠ τ → ‖u v‖ ≤ ‖t‖) :
    Integral (rescale u F) := by
  obtain ⟨n,k,w,V,rfl,hV⟩ := h
  rw [map_sum]
  apply Integral.sum
  intro i
  rw [map_mul,map_prod]
  exact ((Integral.constant (mem_valRingCp.mp (w i).property)).shrink hu).mul
    (Integral.prod fun j => (hV i j).integral ht hu hoff)

end Colmez.Local.Fixed
