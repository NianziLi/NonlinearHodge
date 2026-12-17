import ComplexFiberBundle.Geometry.PeriodMaps.CechScalarExtensionProductCharts
import ComplexFiberBundle.Cohomology.KodairaSpencer.DirectImageClassGerms

noncomputable section
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000
open Filter Topology TopologicalSpace Set
open scoped Manifold
open NonlinearHodge.PaperGeometry.Submersion
open NzLean.HolomorphicConnections.TangentExtensionEvaluation
open NzLean.HolomorphicConnections.TangentExtensionEvaluation.GeometricLeray
namespace ComplexFiberBundle.Geometry.PeriodMaps.DirectImage
variable {S X C A : Type} [TopologicalSpace S] [TopologicalSpace X]
  [TopologicalSpace C] [AddCommGroup A]
  {f : X → S} {s : S} {P : ∀ t : S, Germ (𝓝 t) A → Prop}
  {M : S → Type} [∀ t, AddCommGroup (M t)]


theorem allowedZero {t : S} (E : GermCoordinates t P (M t)) :
    P t (↑(fun _ : S => (0 : A)) : Germ (𝓝 t) A) := by
  obtain ⟨f,hf⟩ := E.representative 0
  have h := E.sub_rep 0 0 f f hf hf
  have he : (↑(fun _ : S => (0 : A)) : Germ (𝓝 t) A) = E.write (0 - 0) := by
    rw [← h]
    apply Germ.coe_eq.mpr
    exact Eventually.of_forall (fun y => (sub_self (f y)).symm)
  rw [he]
  exact E.allowed _

/-- Actual inverse image germ predicate in the total space. -/
def invCoeff (f : X → S) (P : ∀ t : S, Germ (𝓝 t) A → Prop)
    (E : ∀ t, GermCoordinates t P (M t)) : Cech.Coeff X A := fun x =>
  AddSubgroup.ofSub (G := X → A)
    {a | ∃ u : S → A, P (f x) (↑u : Germ (𝓝 (f x)) A) ∧
      ∀ᶠ y in 𝓝 x, a y = u (f y)}
    ⟨0, fun _ => 0, allowedZero (E (f x)), Eventually.of_forall (fun _ => rfl)⟩
    (by
      rintro a ⟨u,hu,ha⟩ b ⟨v,hv,hb⟩
      rw [← sub_eq_add_neg]
      obtain ⟨m,hm⟩ := (E (f x)).onto _ hu
      obtain ⟨n,hn⟩ := (E (f x)).onto _ hv
      refine ⟨fun z => u z - v z,?_,?_⟩
      · rw [(E (f x)).sub_rep m n u v hm.symm hn.symm]
        exact (E (f x)).allowed _
      · exact (ha.and hb).mono (fun _ h => congrArg₂ (· - ·) h.1 h.2))

theorem invCoeff_germs (f : X → S) (E : ∀ t, GermCoordinates t P (M t)) :
    CompareGerms (invCoeff f P E) (invCoeff f P E) := by
  intro x a b ha he
  obtain ⟨u,hu,h⟩ := mem_of_mem_nhds ha
  exact ⟨u,hu,he.symm.trans h⟩

variable (b : FamilyChart f s C)
def back (u : S) (hu : u ∈ b.U) (z : C) : X := (b.chart.symm (⟨u,hu⟩,z)).val
theorem back_base (u : S) (hu : u ∈ b.U) (z : C) : f (back b u hu z) = u :=
  b.symm_over (⟨u,hu⟩,z)

def put (a : S × C → A) (x : X) : A := by
  classical
  exact if hx : f x ∈ b.U then a (f x,(b.chart ⟨x,hx⟩).2) else 0

theorem put_back (a : S × C → A) (u : S) (hu : u ∈ b.U) (z : C) :
    put b a (back b u hu z) = a (u,z) := by
  have h : f (back b u hu z) ∈ b.U := by rw [back_base b]; exact hu
  unfold put
  rw [dite_eq_left h]
  change a (f (back b u hu z),(b.chart (b.chart.symm (⟨u,hu⟩,z))).2) = _
  rw [b.chart.apply_symm_apply, back_base b]

theorem pull_at (E : ∀ t, GermCoordinates t P (M t))
    {u : S} (hu : u ∈ b.U) (z : C) (a : X → A)
    (ha : a ∈ invCoeff f P E (back b u hu z)) :
    PulledAt P (b.sectionValue a) (u,z) := by
  obtain ⟨v,hv,he⟩ := ha
  have hi : IsOpenMap (Subtype.val : ↥b.U → S) := b.openSet.isOpenEmbedding_subtypeVal.isOpenMap
  have hc : Continuous (fun p => (b.chart.symm p).val) :=
    continuous_subtype_val.comp b.chart.symm.continuous
  have hn := (hi.prodMap (IsOpenMap.id (X := C))).image_mem_nhds
      (hc.continuousAt.preimage_mem_nhds (x := (⟨u,hu⟩,z)) he)
  have hl : ∀ᶠ q in 𝓝 (u,z), b.sectionValue a q = v q.1 := by
    refine mem_of_superset hn ?_
    rintro _ ⟨⟨t,x⟩,ht,rfl⟩
    change b.sectionValue a (t.val,x) = v t.val
    unfold FamilyChart.sectionValue
    rw [dite_eq_left t.property]
    change a (b.chart.symm (t,x)).val = v (f (b.chart.symm (t,x)).val) at ht
    rw [ht,b.symm_over]
  refine ⟨?_,v,hl⟩
  have h : verticalGerm u (b.sectionValue a) z = (↑v : Germ (𝓝 u) A) :=
    Germ.coe_eq.mpr ((tendsto_id.prodMk_nhds (tendsto_const_nhds (x := z))).eventually hl)
  rw [back_base b] at hv
  exact h.symm ▸ hv

theorem put_at (E : ∀ t, GermCoordinates t P (M t)) (hf : Continuous f)
    {u : S} (hu : u ∈ b.U) (z : C) (a : S × C → A)
    (ha : PulledAt P a (u,z)) :
    put b a ∈ invCoeff f P E (back b u hu z) := by
  obtain ⟨hp,v,hv⟩ := ha
  refine ⟨v,?_,?_⟩
  · rw [back_base b]
    have h : verticalGerm u a z = (↑v : Germ (𝓝 u) A) :=
      Germ.coe_eq.mpr ((tendsto_id.prodMk_nhds (tendsto_const_nhds (x := z))).eventually hv)
    rw [← h]
    exact hp
  · have hi : IsOpenMap (Subtype.val : ↥(f ⁻¹' b.U) → X) :=
      (b.openSet.preimage hf).isOpenEmbedding_subtypeVal.isOpenMap
    let q := b.chart.symm (⟨u,hu⟩,z)
    have hc : Continuous (fun x => ((b.chart x).1.val, (b.chart x).2)) :=
      (continuous_subtype_val.comp b.chart.continuous.fst).prodMk b.chart.continuous.snd
    have hr : ((b.chart q).1.val,(b.chart q).2) = (u,z) := by simp [q]
    have hn := hi.image_mem_nhds (hc.continuousAt.preimage_mem_nhds
      (x := q) (t := {p | a p = v p.1}) (by rw [hr]; exact hv))
    refine mem_of_superset hn ?_
    rintro _ ⟨x,hx,rfl⟩
    change put b a x.val = v (f x.val)
    change a ((b.chart x).1.val,(b.chart x).2) = v (b.chart x).1.val at hx
    rw [b.over] at hx
    unfold put
    rw [dite_eq_left (show f x.val ∈ b.U from x.property)]
    exact hx

def fiberPatch (hf : Continuous f) (W : Set C) : Opens X :=
  ⟨Subtype.val '' (b.chart ⁻¹' (Set.univ ×ˢ interior W)),
    (b.openSet.preimage hf).isOpenEmbedding_subtypeVal.isOpenMap _
      ((isOpen_univ.prod isOpen_interior).preimage b.chart.continuous)⟩

theorem back_patch (hf : Continuous f) (W : Set C)
    (u : S) (hu : u ∈ b.U) (z : C) :
    back b u hu z ∈ fiberPatch b hf W ↔ z ∈ interior W := by
  constructor
  · rintro ⟨x,hx,he⟩
    have h : x = b.chart.symm (⟨u,hu⟩,z) := Subtype.ext he
    have h2 : (b.chart x).2 ∈ interior W := hx.2
    rw [h,b.chart.apply_symm_apply] at h2
    exact h2
  · intro h
    refine ⟨b.chart.symm (⟨u,hu⟩,z), ?_,rfl⟩
    change b.chart (b.chart.symm (⟨u,hu⟩,z)) ∈ (Set.univ ×ˢ interior W)
    rw [b.chart.apply_symm_apply]
    exact ⟨trivial,h⟩

theorem full_back (x : X) (hx : f x ∈ b.U) :
    ∃ z : C, back b (f x) hx z = x := by
  let y : ↥(f ⁻¹' b.U) := ⟨x,hx⟩
  refine ⟨(b.chart y).2,?_⟩
  have he : (⟨f x,hx⟩,(b.chart y).2) = b.chart y := by
    refine Prod.ext ?_ rfl
    exact Subtype.ext (b.over y).symm
  unfold back
  rw [he,b.chart.symm_apply_apply]

end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage
end
