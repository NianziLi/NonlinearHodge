import ComplexFiberBundle.Topology.Surfaces.SurfacePairedEdges

noncomputable section
open Set Metric Filter
open scoped Manifold Topology
namespace ComplexFiberBundle.Topology.Surfaces.DiskCuts
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
  {F : Set (Disk S)} {R : Set (PatchTile S)} {V E : Set S}
  {P Q : PatchTile S}

/-- A particular interval in the oriented boundary of one tile. -/
structure Occurrence (P : PatchTile S) (V E : Set S) where
  i : Fin 4
  mem : i ∈ P.sides
  a : ℝ
  b : ℝ
  gap : Gap (edgeCuts V (P.side i)) a b
  image : P.side i '' Icc a b = E

theorem occurrence_iff : Nonempty (Occurrence P V E) ↔ E ∈ P.edges V := by
  constructor
  · rintro ⟨p⟩
    exact mem_iUnion₂.mpr ⟨p.i,p.mem,p.a,p.b,p.gap,p.image.symm⟩
  · intro h
    obtain ⟨i,hi,a,b,hg,he⟩ := mem_iUnion₂.mp h
    exact ⟨⟨i,hi,a,b,hg,he.symm⟩⟩

namespace Occurrence

lemma unique (g : P.Good F) (p q : Occurrence P V E) : p = q := by
  obtain ⟨he,ha,hb⟩ := g.unique_occurrence p.mem q.mem p.gap q.gap
    (p.image.trans q.image.symm)
  cases p
  cases q
  dsimp only at he ha hb
  subst_vars
  rfl

variable (p : Occurrence P V E)

def value (s : Icc p.a p.b) : ↥E := ⟨P.side p.i s.val, p.image.subset (mem_image_of_mem _ s.property)⟩

lemma continuous (g : P.Good F) : Continuous p.value :=
  ((g.side_continuous p.i).mono p.gap.within_side).domRestrict.subtype_mk _

lemma bijective (g : P.Good F) : Function.Bijective p.value := by
  constructor
  · intro s t he
    exact Subtype.ext (g.side_inj p.mem (p.gap.within_side s.property)
      (p.gap.within_side t.property) (congrArg Subtype.val he))
  · intro x
    obtain ⟨s,hs,hx⟩ := p.image.symm.subset x.property
    exact ⟨⟨s,hs⟩,Subtype.ext hx⟩

variable [T2Space S]

def parametrization (g : P.Good F) : ↥(Icc p.a p.b) ≃ₜ ↥E :=
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective p.value (p.bijective g))
    (p.continuous g)

def between (q : Occurrence Q V E) (g : P.Good F) (g' : Q.Good F) :
    ↥(Icc p.a p.b) ≃ₜ ↥(Icc q.a q.b) :=
  (p.parametrization g).trans (q.parametrization g').symm

theorem between_value (q : Occurrence Q V E) (g : P.Good F) (g' : Q.Good F)
    (s : Icc p.a p.b) : q.value (p.between q g g' s) = p.value s :=
  (q.parametrization g').apply_symm_apply (p.parametrization g s)

end Occurrence

lemma interval_order {a b c d : ℝ} (hab : a < b)
    (e : ↥(Icc a b) ≃ₜ ↥(Icc c d)) : StrictMono e ∨ StrictAnti e := by
  classical
  let f : ℝ → ℝ := fun s => if hs : s ∈ Icc a b then (e ⟨s,hs⟩).val else 0
  have he : (Icc a b).domRestrict f = fun s => (e s).val := by
    ext s
    exact dite_eq_left s.property
  have hc : ContinuousOn f (Icc a b) := by
    rw [continuousOn_iff_continuous_domRestrict,he]
    exact continuous_subtype_val.comp e.continuous
  have hi : InjOn f (Icc a b) := by
    intro s hs t ht h
    simp only [f,dite_eq_left hs,dite_eq_left ht] at h
    exact congrArg Subtype.val (e.injective (Subtype.ext h))
  rcases hc.strictMonoOn_of_injOn_Icc' hab.le hi with hm|hm
  · left
    intro s t h
    have hh := hm s.property t.property h
    change (e s).val < (e t).val
    simpa only [f,dite_eq_left s.property,dite_eq_left t.property] using hh
  · right
    intro s t h
    have hh := hm s.property t.property h
    change (e t).val < (e s).val
    simpa only [f,dite_eq_left s.property,dite_eq_left t.property] using hh

theorem Occurrence.unique_pairing [T2Space S] (p : Occurrence P V E) (q : Occurrence Q V E)
    (g : P.Good F) (g' : Q.Good F) :
    ∃! e : ↥(Icc p.a p.b) ≃ₜ ↥(Icc q.a q.b),
      (∀ s, q.value (e s) = p.value s) ∧ (StrictMono e ∨ StrictAnti e) := by
  refine ⟨p.between q g g',⟨p.between_value q g g',interval_order p.gap.lt _⟩,?_⟩
  intro e he
  ext s
  exact congrArg Subtype.val ((q.bijective g').injective
    ((he.1 s).trans (p.between_value q g g' s).symm))

/-- The two copies of each geometric edge carry a unique monotone or
antitone matching homeomorphism. No sign is chosen at this stage. -/
def PairingData (R : Set (PatchTile S)) (V : Set S) : Prop :=
  ∀ E ∈ allEdges R V, ∃ P ∈ R, ∃ Q ∈ R, P ≠ Q ∧
    ∃ (p : Occurrence P V E) (q : Occurrence Q V E),
      ∃! e : ↥(Icc p.a p.b) ≃ₜ ↥(Icc q.a q.b),
        (∀ s, q.value (e s) = p.value s) ∧ (StrictMono e ∨ StrictAnti e)

theorem EdgePartition.pairing [T2Space S] (h : EdgePartition F R V) : PairingData R V := by
  intro E he
  obtain ⟨P,hp,Q,hq,hn,hb,_⟩ := h.paired E he
  obtain ⟨p⟩ := occurrence_iff.mpr ((hb P hp).mpr (Or.inl rfl))
  obtain ⟨q⟩ := occurrence_iff.mpr ((hb Q hq).mpr (Or.inr rfl))
  exact ⟨P,hp,Q,hq,hn,p,q,p.unique_pairing q (h.partition.good P hp) (h.partition.good Q hq)⟩

end ComplexFiberBundle.Topology.Surfaces.DiskCuts
end
