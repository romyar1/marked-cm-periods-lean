import ColmezArithmetic.StageGram

/-!
# Archimedean rows for the actual progression

The coefficients include the multiplicity of the intermediate classes.
The allowances are deduced from bounds on the individual quantities in
the diagram and the estimates on the primitive tangent coordinates.
-/
noncomputable section
open NumberField SharedLean.CM Finset Real
open scoped Classical
namespace Colmez.ChosenBottom.Stage
open Scales
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (hx : 8 ≤ x) (l : s.Levels)

def modulus := (discr a.F).natAbs * q a.Q x

def stackCost := Arch.sourceCost s.f (Fintype.card (Rows x 0)) (modulus (a := a) (x := x))
  (l.p₀ * l.p₁ * l.N) (Scales.a a.Q x) s.long.card

def coeffCost := Arch.classCoefficientCost (Rows x) s.f (m x) (modulus (a := a) (x := x))
  (l.p₀ * l.p₁) l.N

def branchCost := (s.diagram hx).cost (rankMax x - 1) l.N

def sourceCost := Arch.shortCost (modulus (a := a) (x := x)) s.f (k x) (Scales.A x) (Scales.a a.Q x)

def SmallDiagram (D : Budget a) : Prop :=
  (s.diagram hx).Size (Rows x) (modulus (a := a) (x := x)) (l.p₀ * l.p₁) l.N
    (rankMax x - 1) ((x : ℝ) ^ (D.n / 3))

theorem other_cost {D : Budget a} (h : s.SmallDiagram hx l D) :
    |s.stackCost l + s.coeffCost l + s.branchCost hx l| ≤
      m x * (D.C / 2 * (s.f * (x : ℝ) ^ D.n * (o a.Q x + 1))) := by
  have : NeZero (l.p₀ * l.p₁) := ⟨Nat.mul_ne_zero l.first.prime.ne_zero l.second.prime.ne_zero⟩
  have : NeZero l.N := ⟨l.terminal.prime.ne_zero⟩
  have he := Arch.Restriction.Size.window D.minimum h
  rw [(s.grid hx).1] at he
  have hx' : (1 : ℝ) ≤ x := by exact_mod_cast (by omega : 1 ≤ x)
  have hp : 0 ≤ D.C := by linarith [D.minimum]
  apply he.trans
  change _ ≤ m x * (D.C / 2 * (Fintype.card (InfinitePlace s.L) * (x : ℝ) ^ D.n *
    ((s.diagram hx).o + 1)))
  gcongr
  exact Nat.mul_div_le _ _

variable (M : MarkedSplitting ω j τ s.field)
    (B : CMModel (ω.comp M.ι) (s.field.induce S)) (g : B.Fock)
    (A : CMModel (ω.comp j) S) (D : Budget a)

/-- Separate data for the Schur rate, exterior charge and vacuum
norm at each edge. The tangent logarithms are fixed by the model. -/
structure Profile where
  rate : ℕ → ℝ
  cost : ℕ → ℝ
  vacuum : ℕ → (B.L →+* ℂ) → ℝ

variable (p : Profile s M B)

def edges (r : ℕ) :=
  s.edge hx M B g A l D r (p.rate r) (p.cost r) (p.vacuum r)

def SmallEdges : Prop :=
  ∀ r < m x, (s.edges hx l M B g A D p r).Size ((x : ℝ) ^ (D.n / 2)) (o a.Q x)

theorem edge_cost (h : s.SmallEdges hx l M B g A D p) (r : ℕ) (hr : r < m x) :
    |(s.edges hx l M B g A D p r).error| ≤
      D.C / 2 * (s.f * (x : ℝ) ^ D.n * (o a.Q x + 1)) := by
  have hh : 0 < (s.edges hx l M B g A D p r).H := Nat.succ_pos _
  have hC : 22 ≤ D.C := by linarith [D.minimum]
  have hx' : (1 : ℝ) ≤ x := by exact_mod_cast (by omega : 1 ≤ x)
  have hp : 0 ≤ D.C := by linarith
  apply ((h r hr).window (by omega) (Nat.cast_nonneg _) hh hC).trans
  unfold f
  gcongr
  exact Nat.mul_div_le _ _

end Colmez.ChosenBottom.Stage
