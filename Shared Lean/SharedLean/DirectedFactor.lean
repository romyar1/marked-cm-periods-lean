import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Compactness.Compact

/-! # Factoring a locally constant map through one of a directed family of quotients -/
namespace SharedLean
variable {X Y I : Type*} [TopologicalSpace X] [CompactSpace X] [Nonempty I]
    {A : I → Type*} {f : X → Y}

theorem directed_factor (hf : IsLocallyConstant f) (r : ∀ i, X → A i)
    (hr : ∀ i, IsLocallyConstant (r i))
    (hd : ∀ i j, ∃ k, ∀ x y, r k x = r k y → r i x = r i y ∧ r j x = r j y)
    (h : ∀ x y, (∀ i, r i x = r i y) → f x = f y) :
    ∃ i, ∀ x y, r i x = r i y → f x = f y := by
  let U : I → Set (X × X) := fun i => {p | f p.1 = f p.2 ∨ r i p.1 ≠ r i p.2}
  have ho (i) : IsOpen (U i) := by
    have he := (hf.comp_continuous continuous_fst).prodMk (hf.comp_continuous continuous_snd)
    have hn := ((hr i).comp_continuous continuous_fst).prodMk
      ((hr i).comp_continuous continuous_snd)
    exact (he {p | p.1 = p.2}).union (hn {p | p.1 ≠ p.2})
  have hc : Set.univ ⊆ ⋃ i, U i := by
    rintro ⟨x,y⟩ _
    apply Set.mem_iUnion.mpr
    by_cases he : f x = f y
    · exact ⟨Classical.arbitrary I,Or.inl he⟩
    obtain ⟨i,hi⟩ := not_forall.mp (mt (h x y) he)
    exact ⟨i,Or.inr hi⟩
  have hu : Directed (· ⊆ ·) U := by
    intro i j
    obtain ⟨k,hk⟩ := hd i j
    refine ⟨k,fun p hp => Or.imp_right ?_ hp,fun p hp => Or.imp_right ?_ hp⟩
    · exact fun ne he => ne (hk p.1 p.2 he).1
    · exact fun ne he => ne (hk p.1 p.2 he).2
  obtain ⟨i,hi⟩ := isCompact_univ.elim_directed_cover U ho hc hu
  exact ⟨i,fun x y he => (hi (Set.mem_univ (x,y)) : f x = f y ∨ r i x ≠ r i y).resolve_right
    (fun hn => hn he)⟩

end SharedLean
