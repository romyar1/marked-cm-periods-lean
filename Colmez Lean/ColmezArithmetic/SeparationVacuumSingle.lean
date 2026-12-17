import ColmezArithmetic.SeparationVacuumArithmeticStage
import ColmezArithmetic.SeparationVacuumRatio

/-!
# One comparison between two ordinary power sections

Use the same algebraic sections and embeddings as in the division
calculation. A section of the fourth power, nonvanishing at the
origin, and its pullback by a single integral similitude suffice.
Only proportionality of their directional Taylor readings is used.
The proportionality constants in the two fibres are independent.
-/

noncomputable section
open New New.Space NumberField MvPowerSeries CategoryTheory AlgebraicGeometry CommRingCat
open scoped Classical
namespace Colmez.Vacuum
attribute [local instance] PowerBase.field PowerBase.number PowerBase.abelian PowerBase.integral
  PullbackModel.ring PullbackModel.arc PullbackModel.abelian

private theorem rescale_eq_of_lines {I : Type} [Fintype I] {q : I → ℂ}
    {P Q : MvPowerSeries I ℂ} {a : ℂ} (h : ∀ v : I → ℂ, line (q * v) P = a • line v Q) :
    rescale q P = C a * Q := by
  apply lines_determine
  intro v
  rw [← smul_eq_C_mul]
  have hs : line v (a • Q) = a • line v Q := by
    rw [line, line, ← rescaleAlgHom_apply, ← rescaleAlgHom_apply, map_smul, map_smul]
  rw [hs,← h v,line,line,rescale_rescale]

namespace IntegralSection.Chart
variable {E : Type} [Field E] [CMType E] [WeilData E]
    {L : Type} [Field L] {A : Over (Spec (of (𝓞 L)))} [AddObj A] {H : IntegralSection A}
    {σ : L →+* ℂ} (C : H.Chart σ E) (ρ : ℂ ≃+* ℂ) [WeilData (Fibre E ρ)]
    (C' : H.Chart ((ρ : ℂ →+* ℂ).comp σ) (Fibre E ρ))
    (s t : InfinitePlace E → ℂ)

structure ReadingAt (F G : Series E) (N : ℕ) where
  D : PowerBase N
  X : PullbackModel E N D.Sections D.J
  Y : PullbackModel (Fibre E ρ) N D.Sections D.J
  b : D.FibreMap X
  b' : D.FibreMap Y
  r : D.Sections
  fields : b'.embedding = (ρ : ℂ →+* ℂ).comp b.embedding
  lattice : X.u.lattice = realLattice E Unit
  lattice' : Y.u.lattice = realLattice (Fibre E ρ) Unit
  pull : X.read r = C.read H.S ∘ multiplication E N
  pull' : Y.read r = C'.read H.S ∘ multiplication (Fibre E ρ) N
  germ : D.Sections → MvPowerSeries (InfinitePlace E) D.k
  expansion : ∀ q v, arcTaylor (X.read q) s v =
    line (fun w => v (w,())) ((germ q).map b.embedding * F ^ ((2 * N) ^ 2))
  expansion' : ∀ q (v : TorusSpace E), arcTaylor (Y.read q) (t ∘ (places E ρ).symm)
      (v ∘ Prod.map (places E ρ).symm id) =
    line (fun w => v (w,())) ((germ q).map b'.embedding * G ^ ((2 * N) ^ 2))
  points : ∀ (u : Unit → E) (u' : Unit → Fibre E ρ), N • u ∈ idealLattice E Unit →
    Approximates (E := Fibre E ρ) (finiteImage (E := E) u) N u' →
      ∃ z : D.Points, b.change.pullSection z = X.u.expMap (halfPoint N u) ∧
        b'.change.pullSection z = Y.u.expMap (halfPoint N u')

variable {F G : Series E}

def Proportional (a : Similitude E) (X : C.ReadingAt ρ C' s t F G 1)
    (Y : C.ReadingAt ρ C' s t F G a.b) : Prop :=
  ∃ (p : X.D.Sections) (q : Y.D.Sections) (c d : ℂ), (X.germ p).constantCoeff ≠ 0 ∧
    (∀ v : TorusSpace E, arcTaylor (X.X.read p) s (fun i => a.eigen i.1 * v i) =
      c • arcTaylor (Y.X.read q) s v) ∧
    (∀ v : TorusSpace E, arcTaylor (X.Y.read p) (t ∘ (places E ρ).symm)
        ((fun i => ρ (a.eigen i.1) * v i) ∘ Prod.map (places E ρ).symm id) =
      d • arcTaylor (Y.Y.read q) (t ∘ (places E ρ).symm) (v ∘ Prod.map (places E ρ).symm id))

set_option maxHeartbeats 850000 in
theorem frame_of_sections (a : Similitude E) (X : C.ReadingAt ρ C' s t F G 1)
    (Y : C.ReadingAt ρ C' s t F G a.b) (hf : F.constantCoeff = 1) (hg : G.constantCoeff = 1)
    (h : C.Proportional ρ C' s t a X Y) : FrameLaw ρ F G := by
  obtain ⟨p,q,c,d,hp,hs,ht⟩ := h
  refine FrameLaw.of_section ρ a (a := c) (b := d) hf hg ?_ (X.b.algebraic (X.germ p))
    (Y.b.algebraic (Y.germ q)) (rescale_eq_of_lines ?_) (rescale_eq_of_lines ?_)
  · simpa using hp
  · intro v
    have he := hs (fun i => v i.1)
    rw [X.expansion,Y.expansion] at he
    exact he
  · intro v
    have he := ht (fun i => v i.1)
    rw [X.expansion',Y.expansion',X.fields,Y.fields] at he
    rw [MvPowerSeries.map_map,MvPowerSeries.map_map]
    exact he

def SingleLaw : Prop :=
  ∃ (F G : Series E) (a : Similitude E) (X : ∀ N : ℕ, N ≠ 0 → C.ReadingAt ρ C' s t F G N),
    F.constantCoeff = 1 ∧ G.constantCoeff = 1 ∧
    C.Proportional ρ C' s t a (X 1 one_ne_zero) (X a.b (by have := a.large; omega))

theorem algebraic_of_single (h : C.SingleLaw ρ C' s t) : C.AlgebraicLaw ρ C' s t := by
  obtain ⟨F,G,a,X,hf,hg,hp⟩ := h
  refine ⟨F,G,C.frame_of_sections ρ C' s t a _ _ hf hg hp,fun N hN => ?_⟩
  let V := X N hN
  exact ⟨V.D,V.X,V.Y,V.b,V.b',V.r,V.fields,V.lattice,V.lattice',V.pull,V.pull',
    fun q => ⟨V.germ q,V.expansion q,V.expansion' q⟩,V.points⟩

end IntegralSection.Chart
end Colmez.Vacuum
