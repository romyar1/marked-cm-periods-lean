import ColmezArithmetic.StageArch

/-!
# Assembling one evaluated stage

The geometric inputs use a principal polarization on the stage model.
The local inputs refer to the actual prime-power residue counts in the
original splitting field. The product-formula inequalities and the
asymptotic estimates do not occur among the inputs.
-/
noncomputable section
open NumberField SharedLean.CM Finset Real Matrix
open scoped Classical Matrix ComplexOrder
namespace Colmez.ChosenBottom.Stage
open Scales
local instance (p : Nat.Primes) : Fact (Nat.Prime p.val) := ⟨p.property⟩
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K] [IsGalois ℚ K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (hx : 8 ≤ x) (l : s.Levels) (M : MarkedSplitting ω j τ s.field)
    (B : CMModel (ω.comp M.ι) (s.field.induce S)) (g : B.Fock)
    (A : CMModel (ω.comp j) S) (D : Budget a)

abbrev stageWindow := s.window l D ((arithmeticData K).beta (splitType (ω.comp j) S) τ)
abbrev fraction := localFraction (B.φ.comp M.incl) (splitType (ω.comp j) S) τ

/-- The remaining data of one evaluation. T is the integral embedding
in a tensor basis. Both lists of local estimates must hold for the same
change of representatives U. -/
structure Columns where
  [normal : IsGalois ℚ B.L]
  J : Type
  [rows : Fintype J]
  I : Type
  [coordinates : Fintype I]
  T : Matrix I J ℤ
  embedding : Function.Injective (T.map (Int.cast : ℤ → ℂ)).mulVec
  r : ℕ
  V : Matrix J (Fin r) B.L
  σ₀ : B.L →+* ℂ
  positive : 0 < r
  independent : Function.Injective (V.map σ₀).mulVec
  sourceDim : ℕ
  enough : (sourceDim : ℝ) ≤ 2 * r
  localColumns : ∀ p : Nat.Primes, p ≠ s.terminal l → ∀ ι : B.L →+* PadicAlgCl p.val,
    ∃ U : Matrix J J B.L, (U.map (conjugateAt σ₀))ᵀ * tensorGram B.L T * U = tensorGram B.L T ∧
      (∀ i j, EntryEstimate (s.stageWindow l D) p
        (s.fraction M B p (ι.comp (conjugateAt σ₀))) (entryLoss a.Q D.n x s.f D.c p.val)
        (ι (conjugateAt σ₀ ((U * V) i j)))) ∧
      (∀ i j, EntryEstimate (s.stageWindow l D) p
        (s.fraction M B p ι) (entryLoss a.Q D.n x s.f D.c p.val) (ι ((U * V) i j)))
  terminal : TerminalClearing (conjugateAt σ₀) (tensorGram B.L T) V (s.terminal l)
    (s.stageWindow l D).charge (sourceDim * (s.stageWindow l D).charge)
  profile : s.Profile M B
  diagram : s.SmallDiagram hx l D
  edges : s.SmallEdges hx l M B g A D profile
  source : |s.sourceCost| ≤ D.C * (s.f * (Scales.a a.Q x : ℝ) * log x)
  expansion : ∀ (σ : B.L →+* ℂ) i, Nonempty (Arch.Expansion
    (‖hilbertColumns (T.map (Int.cast : ℤ → ℂ) * V.map σ) i‖ ^ 2)
    (m x) (fun r => (s.edges hx l M B g A D profile r).cost σ)
    (s.stackCost l) (s.coeffCost l) s.sourceCost (s.branchCost hx l)
    ((Scales.A x : ℝ) * Scales.a a.Q x * log l.N))

variable [IsCMField E]
attribute [local instance] Columns.rows Columns.coordinates

/-- Everything in the numerical system, including the archimedean
marked means and the local average, is derived from these data. -/
def system_of_transfer {i : Fin A.n} (hi : A.τ i = τ)
    (ht : M.Transfers B A)
    (h : Regular D x) (v : s.Columns hx l M B g A D) :
    Arch.System (A.C.part A.D i) (rootDiscr E)
      ((arithmeticData K).beta (splitType (ω.comp j) S) τ) a.Q D.n x D.C := by
  let := v.normal
  exact {
    w := s.stageWindow l D
    K := B.L
    J := v.J
    L := v.I
    r := v.r
    c := conjugateAt v.σ₀
    invol := conjugateAt_involutive v.σ₀
    G := tensorGram B.L v.T
    V := v.V
    rank_pos := v.positive
    σ₀ := v.σ₀
    conj := conjugateAt_spec v.σ₀
    pos := tensorGram_pos v.embedding _
    independent := v.independent
    T := v.T.map (Int.cast : ℤ → ℂ)
    gram := tensorGram_map v.T
    N := s.terminal l
    aux := l.p₀ * l.p₁
    terminal_eq := rfl
    aux_eq := rfl
    above_cutoff := s.level_cutoff l
    frac := s.fraction M B
    average := localFraction_average (B.φ.comp M.incl) (splitType (ω.comp j) S) τ
    err := entryLoss a.Q D.n x s.f D.c
    finite := rfl
    error := le_rfl
    integral := tensorGram_integral v.T
    localColumns := v.localColumns
    sourceDim := v.sourceDim
    enough := v.enough
    f := s.f
    b := b a.Q x
    charge := rfl
    terminal := v.terminal
    rank := rfl
    weight := rfl
    cutoff := rfl
    rectangle := rfl
    logWeight := rfl
    marks := rfl
    baseWeight := rfl
    degree := s.degree D h.count
    rd_pos := SharedLean.CM.rootDiscr_pos s.L
    root := h.root s
    auxiliary := l.product_log
    level := l.terminal_log
    finiteSize := h.loss s
    I := InfinitePlace s.L
    long := s.long
    count := congrArg Nat.cast (s.long_card h.count).symm
    edges := s.edges hx l M B g A D v.profile
    geometry := fun r hr => s.edge_geometry_of_transfer hx M B g A l D h hi ht hr _ _ _
    stack := s.stackCost l
    coeff := s.coeffCost l
    source := s.sourceCost
    branch := s.branchCost hx l
    expansion := v.expansion
    sourceSize := v.source
    otherSize := s.other_cost hx l v.diagram
    edgeSize := s.edge_cost hx l M B g A D v.profile v.edges }

def system {P : AbsolutePeriod} {i : Fin A.n} (hi : A.τ i = τ)
    (ha : A.Symbols (periodOn P j)) (hb : B.Symbols (periodOn P M.ι))
    (h : Regular D x) (v : s.Columns hx l M B g A D) :
    Arch.System (A.C.part A.D i) (rootDiscr E)
      ((arithmeticData K).beta (splitType (ω.comp j) S) τ) a.Q D.n x D.C :=
  s.system_of_transfer hx l M B g A D hi (fun e => M.height_above B A ha hb e) h v

end Colmez.ChosenBottom.Stage
