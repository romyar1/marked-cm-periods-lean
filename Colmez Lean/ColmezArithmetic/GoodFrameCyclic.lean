import ColmezArithmetic.CotangentFrame
import ColmezArithmetic.ResidueAction

/-!
# The residual cotangent of a cyclic integral Lie frame
-/

noncomputable section
namespace Colmez.Local.Good

open New.Colmez NumberField SharedLean.CM Module
open scoped Classical
attribute [local instance] Ideal.Quotient.field

variable {E L I : Type} [DecidableEq I] [Field E] [NumberField E] [Field L] [NumberField L]
    {τ : I → E →ₐ[ℚ] L} {M : Submodule (𝓞 L) (I → L)} (F : CyclicFrame τ M)
    (P : Ideal (𝓞 L)) [hP : P.IsMaximal]


theorem quotient_frame_cyclic :
    CyclicAction (quotAction (fun i => integralLabel (τ i)) M F.stable P) := by
  obtain ⟨m,hm,hspan⟩ := F.cyclic P hP
  let z : M := ⟨m,hm⟩
  let w := fun a => latticeAction (fun i => integralLabel (τ i)) M F.stable a z
  let N : Submodule (𝓞 L) M := P • ⊤
  let V := M ⧸ N
  let ρ := quotAction (fun i => integralLabel (τ i)) M F.stable P
  let ξ : V := Submodule.Quotient.mk z
  let D := Submodule.span (𝓞 L ⧸ P) (Set.range fun a => ρ a ξ)
  have hg : (⊤ : Submodule (𝓞 L) M) ≤ Submodule.span (𝓞 L) (Set.range w) ⊔ N := by
    apply (Submodule.map_le_map_iff_of_injective M.injective_subtype _ _).mp
    unfold N
    rw [Submodule.map_top,Submodule.range_subtype,Submodule.map_sup,Submodule.map_span,
      ← Set.range_comp,Submodule.map_smul'',Submodule.map_top,
      Submodule.range_subtype]
    exact hspan
  refine ⟨ξ,eq_top_iff.mpr ?_⟩
  intro v hv
  clear hv
  obtain ⟨v,rfl⟩ := Submodule.Quotient.mk_surjective N v
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp (hg (show v ∈ ⊤ from trivial))
  rw [Submodule.Quotient.mk_add,(Submodule.Quotient.mk_eq_zero _).mpr hy,add_zero]
  change (Submodule.Quotient.mk x : V) ∈ D
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a,rfl⟩ := hx
    exact Submodule.subset_span ⟨a,quotAction_mk _ _ _ _ _ _⟩
  | zero => rw [Submodule.Quotient.mk_zero]; exact D.zero_mem
  | add _ _ _ _ hx hy => rw [Submodule.Quotient.mk_add]; exact D.add_mem hx hy
  | smul r _ _ hx =>
    have he := D.smul_mem (Ideal.Quotient.mk P r) hx
    rw [Module.Quotient.mk_smul_mk] at he
    exact he

theorem dual_frame_cyclic (hfg : M.FG) :
    CyclicAction (transposeAction (quotAction (fun i => integralLabel (τ i)) M F.stable P)) := by
  have hi := Ring.ne_bot_of_isMaximal_of_not_isField hP (RingOfIntegers.not_isField L)
  have hn : P.absNorm ≠ 0 := mt Ideal.absNorm_eq_zero_iff.mp hi
  have hk : (P.absNorm : 𝓞 L ⧸ P) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk P)]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.absNorm_mem P)
  have : Module.Finite (𝓞 L) M := Module.Finite.iff_fg.mpr hfg
  have : Module.Finite (𝓞 L ⧸ P) (M ⧸ (P • ⊤ : Submodule (𝓞 L) M)) :=
    Module.Finite.of_restrictScalars_finite (𝓞 L) (𝓞 L ⧸ P) _
  exact cyclic_transpose hn hk (quotient_frame_cyclic F P)

end Colmez.Local.Good
