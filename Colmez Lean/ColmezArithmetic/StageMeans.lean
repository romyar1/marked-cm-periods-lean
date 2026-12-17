import ColmezArithmetic.ComponentInduction

/-!
# Uniform tangent estimates on long and short places

The complex coefficient field here is the good model's field of
definition. At a long place the height after subtracting the relative
discriminant term is exactly the original marked component.
-/
noncomputable section
open NumberField SharedLean.CM New Finset Real Filter
open scoped Classical
namespace Colmez.ChosenBottom.Stage
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (m : MarkedSplitting ω j τ s.field)
    (B : CMModel (ω.comp m.ι) (s.field.induce S)) (g : B.Fock)

def index (v : InfinitePlace s.L) : Fin B.n :=
  (B.index_for m.ρ (s.represents v)).choose

theorem index_spec (v : InfinitePlace s.L) :
    (ω.comp m.ι).comp (B.τ (s.index m B v)) = (Φ v).toRatAlgHom :=
  (B.index_for m.ρ (s.represents v)).choose_spec.1

theorem long_restriction (v : InfinitePlace s.L) (hv : v ∈ s.long) :
    (B.τ (s.index m B v)).comp s.field.incl = m.incl.comp τ := by
  rw [← m.square]
  have he := (Set.mem_toFinset.mp hv).1
  refine AlgHom.ext fun y => (ω.comp m.ι).injective ?_
  let := a.t
  exact (AlgHom.congr_fun (s.index_spec m B v) (s.field.incl y)).trans
    ((RingHom.congr_fun he (a.data.embedding y)).trans
      (AlgHom.congr_fun m.lift (s.field.incl y)).symm)

def tangent (l : s.Levels) (σ : B.L →+* ℂ) (v : InfinitePlace s.L) : ℝ :=
  log ((l.p₀ * l.p₁ : ℕ) : ℝ) + log (‖g.z σ (s.index m B v)‖ ^ 2)

variable [IsGalois ℚ K] [IsCMField E] (A : CMModel (ω.comp j) S) {P : AbsolutePeriod}

omit [IsGalois ℚ K] [IsCMField E] in
/-- This is the h-star calculation for all A long places at once. -/
theorem marked_mean_of_transfer (l : s.Levels) {k : Fin A.n} (hk : A.τ k = τ)
    (ht : m.Transfers B A)
    (v : InfinitePlace s.L) (hv : v ∈ s.long) :
    Arch.mean (fun σ => s.tangent m B g l σ v) = log ((l.p₀ * l.p₁ : ℕ) : ℝ) +
      (2 * A.C.part A.D k + log (rootDiscr s.L / rootDiscr E)) := by
  have he := s.long_restriction m B v hv
  have h : (B.τ (s.index m B v)).comp s.field.incl = m.incl.comp (A.τ k) :=
    he.trans (congrArg m.incl.comp hk.symm)
  unfold tangent
  rw [g.mean, ht h]
  rfl

theorem marked_mean (l : s.Levels) {k : Fin A.n} (hk : A.τ k = τ)
    (ha : A.Symbols (periodOn P j)) (hb : B.Symbols (periodOn P m.ι))
    (v : InfinitePlace s.L) (hv : v ∈ s.long) :
    Arch.mean (fun σ => s.tangent m B g l σ v) = log ((l.p₀ * l.p₁ : ℕ) : ℝ) +
      (2 * A.C.part A.D k + log (rootDiscr s.L / rootDiscr E)) :=
  s.marked_mean_of_transfer m B g A l hk (fun h => m.height_above B A ha hb h) v hv

def cap (a : ChosenBottom S ((ω.comp j).comp τ)) (A : CMModel (ω.comp j) S)
    (D : Budget a) (x : ℕ) :=
  22 * Scales.L a.Q x + ((∑ k, |2 * A.C.part A.D k|) +
    (D.C * log x + |log (rootDiscr E)|))

omit [IsGalois ℚ K] [IsCMField E] in
theorem cap_nonneg (D : Budget a) (x : ℕ) : 0 ≤ cap a A D x := by
  have hL := Scales.L_one a.Q_pos x
  have h := D.minimum
  have hx := Real.log_natCast_nonneg x
  unfold cap
  positivity

omit [IsCMField E] in
theorem mean_bound_of_transfer (l : s.Levels) {D : Budget a} (h : Regular D x)
    (ht : m.Transfers B A)
    (v : InfinitePlace s.L) :
    Arch.mean (fun σ => s.tangent m B g l σ v) ≤ cap a A D x := by
  obtain ⟨k, hk⟩ := m.above B A (s.index m B v)
  unfold tangent cap
  rw [g.mean, ht hk, Real.log_div (SharedLean.CM.rootDiscr_pos _).ne'
    (SharedLean.CM.rootDiscr_pos _).ne']
  refine add_le_add l.product_log.2 (add_le_add ?_ ?_)
  · exact (le_abs_self _).trans (single_le_sum (f := fun i => |2 * A.C.part A.D i|)
      (fun _ _ => abs_nonneg _) (mem_univ k))
  · rw [sub_eq_add_neg]
    exact add_le_add ((le_abs_self _).trans (h.root s)) (neg_le_abs _)

theorem mean_bound (l : s.Levels) {D : Budget a} (h : Regular D x)
    (ha : A.Symbols (periodOn P j)) (hb : B.Symbols (periodOn P m.ι))
    (v : InfinitePlace s.L) :
    Arch.mean (fun σ => s.tangent m B g l σ v) ≤ cap a A D x :=
  s.mean_bound_of_transfer m B g A l h (fun e => m.height_above B A ha hb e) v

end Colmez.ChosenBottom.Stage
