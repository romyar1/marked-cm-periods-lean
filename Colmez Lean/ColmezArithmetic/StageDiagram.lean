import ColmezArithmetic.StageMeans
import ColmezArithmetic.ArchBudget

/-!
# The rank progression and the actual edge geometry at a marked stage

The doubled ranks are even for the rounded parameters. This chooses
the rectangular heights, short rows and long rows from the scale, and
derives all the bounds on the resulting edge diagrams.
-/
noncomputable section
open NumberField SharedLean.CM Finset Real
open scoped Classical
namespace Colmez
namespace Scales
variable {x : ℕ}

theorem half_ranks (hx : 8 ≤ x) :
    2 * (k x / 2) = k x ∧ 2 * ((t x + 1) / 2) = t x + 1 := by
  have hR : Odd (R x) := (show Odd (3 : ℕ) by decide).pow
  have hm : 2 ∣ m x := by
    have h : 2 ≤ m x := by
      have h₁ : 1 ≤ (x : ℝ) := by exact_mod_cast (by omega : 1 ≤ x)
      have h₂ : (2 : ℝ) ≤ √x := (Real.le_sqrt (by norm_num) (by positivity)).mpr
        (by norm_num; exact_mod_cast (by omega : 4 ≤ x))
      exact_mod_cast h₂.trans (m_bounds h₁).1
    unfold m at h ⊢
    apply dvd_pow_self
    intro he
    simp [he] at h
  obtain ⟨r, hr⟩ := hR
  unfold k t
  omega

theorem diagram_parameters (hx : 8 ≤ x) (o : ℕ) :
    0 < k x / 2 ∧ 0 < (t x + 1) / 2 ∧ (t x + 1) / 2 ≤ R x ^ 8 ∧
    k x / 2 ≤ o + 2 * R x ^ 8 := by
  have hk := (k_bounds (by omega : 4 ≤ x)).1
  have hR : 8 ≤ R x :=
    hx.trans ((Nat.le_self_pow (by decide : 5 ≠ 0) x).trans (R_bounds (by omega : 1 ≤ x)).1)
  have h₁ : 8 * R x ≤ R x ^ 8 := (Nat.mul_le_mul_right _ hR).trans
    (by rw [← sq]; exact Nat.pow_le_pow_right (by omega) (by decide))
  unfold k at hk ⊢
  unfold t
  omega

abbrev Rows (x j : ℕ) := Fin (k x + j * (t x + 1))
end Scales

namespace ChosenBottom.Stage
open Scales
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (hx : 8 ≤ x)

def diagram : Arch.Restriction (InfinitePlace s.L) :=
  Arch.Restriction.progression (k x / 2) ((Scales.t x + 1) / 2) (R x ^ 8) (o a.Q x)
    (Scales.a a.Q x) (m x) s.long (diagram_parameters hx (o a.Q x)).1
    (diagram_parameters hx (o a.Q x)).2.2.1 (diagram_parameters hx (o a.Q x)).2.2.2 (m_pos x)

theorem grid : (s.diagram hx).m = m x ∧ (s.diagram hx).Grid :=
  Arch.Restriction.progression_grid s.long (diagram_parameters hx (o a.Q x)).1
    (diagram_parameters hx (o a.Q x)).2.2.1 (diagram_parameters hx (o a.Q x)).2.2.2 (m_pos x)
    (diagram_parameters hx (o a.Q x)).2.1

theorem row_rank (r : ℕ) : Fintype.card (Rows x r) = (s.diagram hx).rank r := by
  rw [Fintype.card_fin]
  change _ = 2 * (k x / 2) + r * (2 * ((Scales.t x + 1) / 2))
  rw [(half_ranks hx).1, (half_ranks hx).2]

variable (M : MarkedSplitting ω j τ s.field)
    (B : CMModel (ω.comp M.ι) (s.field.induce S)) (g : B.Fock)
    (A : CMModel (ω.comp j) S) (l : s.Levels) (D : Budget a)

def edge (r : ℕ) (rate cost : ℝ) (vac : (B.L →+* ℂ) → ℝ) :=
  (s.diagram hx).edge (Rows x r) (Rows x (r + 1))
    rate cost (cap a A D x) vac (s.tangent M B g l)

variable [IsGalois ℚ K] [IsCMField E] {P : AbsolutePeriod}

omit [IsCMField E] in
theorem edge_geometry_of_transfer (h : Regular D x) {i : Fin A.n} (hi : A.τ i = τ)
    (ht : M.Transfers B A)
    {r : ℕ} (hr : r < m x) (rate cost : ℝ) (vac : (B.L →+* ℂ) → ℝ) :
    (s.edge hx M B g A l D r rate cost vac).Bounds s.long (Scales.a a.Q x)
      (log ((l.p₀ * l.p₁ : ℕ) : ℝ) + (2 * A.C.part A.D i + log (rootDiscr s.L / rootDiscr E))) :=
  (s.diagram hx).geometry (s.grid hx).2 (by rw [(s.grid hx).1]; exact hr)
    (s.row_rank hx r) (s.row_rank hx (r + 1)) rate cost vac (s.tangent M B g l)
    (cap_nonneg A D x) (s.marked_mean_of_transfer M B g A l hi ht) (s.mean_bound_of_transfer M B g A l h ht)

theorem edge_geometry (h : Regular D x) {i : Fin A.n} (hi : A.τ i = τ)
    (ha : A.Symbols (periodOn P j)) (hb : B.Symbols (periodOn P M.ι))
    {r : ℕ} (hr : r < m x) (rate cost : ℝ) (vac : (B.L →+* ℂ) → ℝ) :
    (s.edge hx M B g A l D r rate cost vac).Bounds s.long (Scales.a a.Q x)
      (log ((l.p₀ * l.p₁ : ℕ) : ℝ) + (2 * A.C.part A.D i + log (rootDiscr s.L / rootDiscr E))) :=
  s.edge_geometry_of_transfer hx M B g A l D h hi (fun e => M.height_above B A ha hb e) hr rate cost vac

end ChosenBottom.Stage
end Colmez
