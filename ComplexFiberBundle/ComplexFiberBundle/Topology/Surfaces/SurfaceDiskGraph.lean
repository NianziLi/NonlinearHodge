import ComplexFiberBundle.Topology.Surfaces.SurfaceDiskCover
import Mathlib.Topology.Order.Compact

noncomputable section
open Set Metric Filter
open scoped Manifold Topology
namespace ComplexFiberBundle.Topology.Surfaces.DiskCuts
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- A closed interval between two successive cuts. -/
structure Gap (C : Set ℝ) (a b : ℝ) : Prop where
  left : a ∈ C
  right : b ∈ C
  lt : a < b
  clean : ∀ t ∈ C, t ≤ a ∨ b ≤ t

lemma gap_cover {C : Set ℝ} (hc : C.Finite) {u v t : ℝ}
    (hu : u ∈ C) (hv : v ∈ C) (ht : t ∈ Ico u v) :
    ∃ a b, Gap C a b ∧ t ∈ Ico a b := by
  obtain ⟨a,ha,hmax⟩ := (hc.inter_of_left (Iic t)).isCompact.exists_isMaxOn
    ⟨u,hu,ht.1⟩ (continuousOn_id : ContinuousOn (fun x : ℝ => x) _)
  obtain ⟨b,hb,hmin⟩ := (hc.inter_of_left (Ioi t)).isCompact.exists_isMinOn
    ⟨v,hv,ht.2⟩ (continuousOn_id : ContinuousOn (fun x : ℝ => x) _)
  refine ⟨a,b,⟨ha.1,hb.1,lt_of_le_of_lt ha.2 hb.2,?_⟩,ha.2,hb.2⟩
  intro x hx
  rcases le_or_gt x t with h|h
  · exact Or.inl (hmax ⟨hx,h⟩)
  · exact Or.inr (hmin ⟨hx,h⟩)

lemma Gap.eq {C : Set ℝ} {a b c d t : ℝ} (p : Gap C a b) (q : Gap C c d)
    (h : t ∈ Ioo a b) (k : t ∈ Icc c d) : a = c ∧ b = d := by
  obtain ⟨h₁,h₂⟩ := h
  obtain ⟨k₁,k₂⟩ := k
  have e : c ≤ a := (p.clean c q.left).resolve_right (by linarith)
  have f : b ≤ d := (p.clean d q.right).resolve_left (by linarith)
  exact ⟨le_antisymm ((q.clean a p.left).resolve_right (by linarith)) e,
    le_antisymm f ((q.clean b p.right).resolve_left (by linarith))⟩

/-- Extra cut points are allowed to make further subdivisions compatible
between overlapping charts. Two fixed cuts exclude loop edges. -/
structure Suitable (F : Set (Disk S)) (V : Set S) : Prop where
  finite : V.Finite
  crossing : nodes F ⊆ V
  left : ∀ A ∈ F, A.edge (-Real.pi) ∈ V
  middle : ∀ A ∈ F, A.edge 0 ∈ V

def marks (F : Set (Disk S)) : Set S :=
  nodes F ∪ ((fun A : Disk S => A.edge (-Real.pi)) '' F) ∪ ((fun A : Disk S => A.edge 0) '' F)

lemma marks_suitable [T2Space S] {F : Set (Disk S)} (h : General F) : Suitable F (marks F) :=
  ⟨(h.nodes_finite.union (h.finite.image _)).union (h.finite.image _),
    fun _ hx => Or.inl (Or.inl hx),fun A hA => Or.inl (Or.inr ⟨A,hA,rfl⟩),
    fun A hA => Or.inr ⟨A,hA,rfl⟩⟩

def skeleton (F : Set (Disk S)) : Set S := ⋃ A ∈ F, A.rim

lemma marks_subset (F : Set (Disk S)) : marks F ⊆ skeleton F := by
  rintro y ((h|⟨A,hA,rfl⟩)|⟨A,hA,rfl⟩)
  · obtain ⟨A,hA,_,_,_,ha,_⟩ := h
    exact mem_biUnion hA ha
  · exact mem_biUnion hA (A.edge_mem _)
  · exact mem_biUnion hA (A.edge_mem _)

lemma skeleton_compact {F : Set (Disk S)} (h : F.Finite) : IsCompact (skeleton F) :=
  h.isCompact_biUnion fun A _ => A.rim_compact

def cuts (V : Set S) (A : Disk S) : Set ℝ :=
  Icc (-Real.pi) Real.pi ∩ A.edge ⁻¹' V

lemma Disk.seam (A : Disk S) : A.edge (-Real.pi) = A.edge Real.pi := by
  apply congrArg A.coord.symm
  have h := (periodic_circleMap A.c A.r).sub_eq Real.pi
  rwa [show Real.pi - 2 * Real.pi = -Real.pi by ring] at h

lemma Disk.edge_inj (A : Disk S) {s t : ℝ}
    (h : |s-t| < 2 * Real.pi) (e : A.edge s = A.edge t) : s = t := by
  have h' := congrArg A.coord e
  rw [A.edge_coord,A.edge_coord] at h'
  exact eq_of_circleMap_eq A.pos.ne' h h'

lemma cuts_finite {V : Set S} (h : V.Finite) (A : Disk S) : (cuts V A).Finite := by
  have hI : InjOn A.edge (Ico (-Real.pi) Real.pi) := by
    rintro s ⟨hs,hs'⟩ t ⟨ht,ht'⟩
    exact A.edge_inj (abs_lt.mpr ⟨by linarith,by linarith⟩)
  have hf : (Ico (-Real.pi) Real.pi ∩ A.edge ⁻¹' V).Finite :=
    h.of_injOn (f := A.edge) (fun _ hx => hx.2) (hI.mono inter_subset_left)
  apply (hf.insert Real.pi).subset
  rintro t ⟨⟨ht,ht'⟩,hh⟩
  rcases ht'.eq_or_lt with e|e
  · exact Or.inl e
  · exact Or.inr ⟨⟨ht,e⟩,hh⟩

structure Arc (F : Set (Disk S)) (V : Set S) where
  disk : Disk S
  mem : disk ∈ F
  a : ℝ
  b : ℝ
  gap : Gap (cuts V disk) a b

variable {F : Set (Disk S)} {V : Set S}

theorem arcs_finite (h : F.Finite) (k : V.Finite) : Finite (Arc F V) := by
  let := h.to_subtype
  let (A : F) := (cuts_finite k A.val).to_subtype
  let e : Arc F V → Σ A : F, (↥(cuts V A.val) × ↥(cuts V A.val)) :=
    fun p => ⟨⟨p.disk,p.mem⟩,⟨p.a,p.gap.left⟩,⟨p.b,p.gap.right⟩⟩
  apply Finite.of_injective e
  rintro ⟨A,hA,a,b,ha⟩ ⟨B,hB,c,d,hb⟩ eq
  have d₁ : A = B := congrArg (fun z => z.1.val) eq
  have d₂ : a = c := congrArg (fun z => z.2.1.val) eq
  have d₃ : b = d := congrArg (fun z => z.2.2.val) eq
  subst B c d
  rfl

namespace Arc
variable (p : Arc F V)
def closedArc : Set S := p.disk.edge '' Icc p.a p.b
def openArc : Set S := p.disk.edge '' Ioo p.a p.b
def value (t : Icc p.a p.b) : S := p.disk.edge t.val

lemma range_value : range p.value = p.closedArc := by
  ext x
  exact ⟨fun ⟨t,h⟩ => ⟨t.val,t.property,h⟩,fun ⟨t,h,e⟩ => ⟨⟨t,h⟩,e⟩⟩

lemma value_continuous : Continuous p.value := p.disk.edge_continuous.comp continuous_subtype_val

lemma start_mem : p.disk.edge p.a ∈ V := p.gap.left.2
lemma end_mem : p.disk.edge p.b ∈ V := p.gap.right.2
lemma contained {t : ℝ} (ht : t ∈ Icc p.a p.b) : t ∈ Icc (-Real.pi) Real.pi :=
  ⟨p.gap.left.1.1.trans ht.1,ht.2.trans p.gap.right.1.2⟩

lemma value_embedding [T2Space S] (h : Suitable F V) :
    Topology.IsClosedEmbedding p.value := by
  apply p.value_continuous.isClosedEmbedding
  intro t u e
  apply Subtype.ext
  apply p.disk.edge_inj _ e
  have h0 : 0 ∈ cuts V p.disk :=
    ⟨⟨neg_nonpos.mpr Real.pi_pos.le,Real.pi_pos.le⟩,h.middle _ p.mem⟩
  have h₁ := (p.contained t.property).1
  have h₂ := (p.contained t.property).2
  have k₁ := (p.contained u.property).1
  have k₂ := (p.contained u.property).2
  have ht := t.property
  have hu := u.property
  rcases p.gap.clean _ h0 with ha|hb <;>
    exact abs_lt.mpr ⟨by linarith [ht.1,ht.2,hu.1,hu.2,Real.pi_pos],
      by linarith [ht.1,ht.2,hu.1,hu.2,Real.pi_pos]⟩

lemma open_avoids : Disjoint p.openArc V := by
  apply disjoint_left.mpr
  rintro _ ⟨t,ht,rfl⟩ h
  rcases p.gap.clean t ⟨p.contained (Ioo_subset_Icc_self ht),h⟩ with e|e
  · exact (not_le.mpr ht.1) e
  · exact (not_le.mpr ht.2) e

lemma closed_sub : p.closedArc ⊆ p.disk.rim := by
  rintro _ ⟨t,_,rfl⟩
  exact p.disk.edge_mem t

lemma open_sub : p.openArc ⊆ p.closedArc := image_mono Ioo_subset_Icc_self

lemma endpoint_of_mem {t : ℝ} (ht : t ∈ Icc p.a p.b) (hv : p.disk.edge t ∈ V) :
    t = p.a ∨ t = p.b := by
  rcases p.gap.clean t ⟨p.contained ht,hv⟩ with h|h
  · exact Or.inl (le_antisymm h ht.1)
  · exact Or.inr (le_antisymm ht.2 h)

theorem unique (h : Suitable F V) (q : Arc F V)
    {x : S} (hx : x ∈ p.openArc) (hy : x ∈ q.closedArc) : p = q := by
  have e : p.disk = q.disk := by
    by_contra hn
    exact disjoint_left.mp p.open_avoids hx
      (h.crossing ⟨p.disk,p.mem,q.disk,q.mem,hn,p.closed_sub (p.open_sub hx),q.closed_sub hy⟩)
  obtain ⟨t,ht,rfl⟩ := hx
  obtain ⟨s,hs,he⟩ := hy
  rw [← e] at he
  have h₁ := p.gap.left.1.1.trans_lt ht.1
  have h₂ := ht.2.trans_le p.gap.right.1.2
  have k₁ := (q.contained hs).1
  have k₂ := (q.contained hs).2
  obtain rfl : s = t := p.disk.edge_inj (abs_lt.mpr ⟨by linarith,by linarith⟩) he
  have hq := q.gap
  rw [← e] at hq
  obtain ⟨ha,hb⟩ := p.gap.eq hq ht hs
  cases p
  cases q
  dsimp only at e ha hb
  subst_vars
  rfl

theorem arcs_meet (h : Suitable F V) (q : Arc F V) (hne : p ≠ q) :
    p.closedArc ∩ q.closedArc ⊆ V := by
  rintro _ ⟨⟨t,⟨hl,hr⟩,rfl⟩,hq⟩
  rcases hl.eq_or_lt with he|he
  · rw [← he]
    exact p.start_mem
  rcases hr.eq_or_lt with e|e
  · rw [e]
    exact p.end_mem
  exact (hne (p.unique h q ⟨t,⟨he,e⟩,rfl⟩ hq)).elim

end Arc

theorem arcs_cover (h : Suitable F V) :
    skeleton F = ⋃ p : Arc F V, p.closedArc := by
  ext x
  constructor
  · intro hx
    obtain ⟨A,hA,hx⟩ := mem_iUnion₂.mp hx
    rw [A.rim_image] at hx
    obtain ⟨t,ht,rfl⟩ := hx
    have h₀ : -Real.pi ∈ cuts V A := ⟨⟨le_rfl,by linarith [Real.pi_pos]⟩,h.left _ hA⟩
    have h₁ : Real.pi ∈ cuts V A :=
      ⟨⟨by linarith [Real.pi_pos],le_rfl⟩,(show A.edge Real.pi ∈ V by rw [← A.seam]; exact h.left _ hA)⟩
    have hc (s : ℝ) (hs : s ∈ Ico (-Real.pi) Real.pi) :
        A.edge s ∈ ⋃ p : Arc F V, p.closedArc := by
      obtain ⟨a,b,hg,hs'⟩ := gap_cover (cuts_finite h.finite A) h₀ h₁ hs
      exact mem_iUnion.mpr ⟨⟨A,hA,a,b,hg⟩,s,Ico_subset_Icc_self hs',rfl⟩
    rcases ht.2.eq_or_lt with e|e
    · rw [e,← A.seam]
      exact hc _ ⟨le_rfl,by linarith [Real.pi_pos]⟩
    exact hc _ ⟨ht.1,e⟩
  · intro hx
    obtain ⟨p,hp⟩ := mem_iUnion.mp hx
    exact mem_biUnion p.mem (p.closed_sub hp)

/-- The map from the disjoint union of the parameter intervals. -/
abbrev ArcUnion (F : Set (Disk S)) (V : Set S) := Σ p : Arc F V, Icc p.a p.b

def realize (z : ArcUnion F V) : ↥(skeleton F) :=
  ⟨z.1.value z.2,mem_biUnion z.1.mem (z.1.disk.edge_mem z.2.val)⟩

theorem realize_quotient [T2Space S] (h : F.Finite) (k : Suitable F V) :
    Topology.IsQuotientMap (realize (F := F) (V := V)) := by
  let := arcs_finite h k.finite
  apply Topology.IsQuotientMap.of_surjective_continuous
  · intro x
    obtain ⟨p,hp⟩ := mem_iUnion.mp ((arcs_cover k) ▸ x.property :
      x.val ∈ ⋃ p : Arc F V, p.closedArc)
    rw [← p.range_value] at hp
    obtain ⟨t,ht⟩ := hp
    exact ⟨⟨p,t⟩,Subtype.ext ht⟩
  · exact continuous_sigma_iff.mpr fun p =>
      p.value_continuous.subtype_mk (fun t => mem_biUnion p.mem (p.disk.edge_mem t.val))

theorem realize_fibers [T2Space S] (h : Suitable F V)
    (z w : ArcUnion F V) (e : realize z = realize w) :
    z = w ∨ ((z.2.val = z.1.a ∨ z.2.val = z.1.b) ∧
      (w.2.val = w.1.a ∨ w.2.val = w.1.b)) := by
  obtain ⟨p,t⟩ := z
  obtain ⟨q,u⟩ := w
  have he : p.value t = q.value u := congrArg Subtype.val e
  by_cases hp : p = q
  · subst q
    have et := (p.value_embedding h).injective he
    subst u
    exact Or.inl rfl
  have hv : p.value t ∈ V :=
    p.arcs_meet h q hp ⟨⟨t.val,t.property,rfl⟩,u.val,u.property,he.symm⟩
  exact Or.inr ⟨p.endpoint_of_mem t.property hv,q.endpoint_of_mem u.property (show q.value u ∈ V from he ▸ hv)⟩

/-- A connected piece missing a rim lies on one side of it. -/
theorem Disk.side [T2Space S] (A : Disk S) {C : Set S} (hc : IsPreconnected C)
    (he : Disjoint C A.rim) : C ⊆ A.core ∨ C ⊆ A.carrierᶜ := by
  have hu := A.core_open
  have hv := A.carrier_compact.isClosed.isOpen_compl
  have hd : Disjoint A.core A.carrierᶜ := disjoint_compl_right.mono_left A.core_sub
  have hs : C ⊆ A.core ∪ A.carrierᶜ := by
    intro y hy
    by_cases hy' : y ∈ A.carrier
    · have hl : dist (A.coord y) A.c ≤ A.r := hy'.2
      have hne : dist (A.coord y) A.c ≠ A.r :=
        fun e => disjoint_left.mp he hy ⟨hy'.1,e⟩
      exact Or.inl ⟨hy'.1,hl.lt_of_ne hne⟩
    · exact Or.inr hy'
  by_cases h : (C ∩ A.core).Nonempty
  · exact Or.inl (hc.subset_left_of_subset_union hu hv hd hs h)
  · exact Or.inr fun _ hy => (hs hy).resolve_left fun hx => h ⟨_,hy,hx⟩

def Disk.closed_chart (A : Disk S) : ↥A.carrier ≃ₜ ↥(closedBall A.c A.r) where
  toFun x := ⟨A.coord x.val,x.property.2⟩
  invFun z := ⟨A.coord.symm z.val,A.coord.map_target (A.fits z.property),by
    change A.coord (A.coord.symm z.val) ∈ closedBall A.c A.r
    rw [A.coord.right_inv (A.fits z.property)]
    exact z.property⟩
  left_inv x := Subtype.ext (A.coord.left_inv x.property.1)
  right_inv z := Subtype.ext (A.coord.right_inv (A.fits z.property))
  continuous_toFun :=
    (A.coord.continuousOn.mono (show A.carrier ⊆ A.coord.source from fun _ h => h.1)
      |>.domRestrict).subtype_mk _
  continuous_invFun := (A.coord.continuousOn_symm.mono A.fits).domRestrict.subtype_mk _

theorem component_in_disk [T2Space S] (hc : ∀ x : S, ∃ A ∈ F, x ∈ A.core)
    {x : S} (hx : x ∉ skeleton F) :
    ∃ A ∈ F, connectedComponentIn (skeleton F)ᶜ x ⊆ A.core ∧
      closure (connectedComponentIn (skeleton F)ᶜ x) ⊆ A.carrier := by
  obtain ⟨A,hA,ha⟩ := hc x
  have hd : Disjoint (connectedComponentIn (skeleton F)ᶜ x) A.rim :=
    disjoint_left.mpr fun y hy h => connectedComponentIn_subset _ x hy (mem_biUnion hA h)
  have hi := (A.side isPreconnected_connectedComponentIn hd).resolve_right
    (fun h => h (mem_connectedComponentIn hx) (A.core_sub ha))
  exact ⟨A,hA,hi,closure_minimal (hi.trans A.core_sub) A.carrier_compact.isClosed⟩

/-- A cut graph on the surface itself. The quotient statement supplies
the topology, and the fiber statement says that the quotient only glues
endpoints. The closures of the complementary regions remain inside charts. -/
theorem finiteCutGraph [IsManifold 𝓘(ℂ,ℂ) ⊤ S] [CompactSpace S] [T2Space S] :
    ∃ (F : Set (Disk S)) (V : Set S), General F ∧ (∀ x, ∃ A ∈ F, x ∈ A.core) ∧
      Suitable F V ∧ V ⊆ skeleton F ∧ Finite (Arc F V) ∧
      (∀ p : Arc F V, Topology.IsClosedEmbedding p.value ∧ Disjoint p.openArc V) ∧
      Topology.IsQuotientMap (realize (F := F) (V := V)) ∧
      (∀ z w : ArcUnion F V, realize z = realize w →
        z = w ∨ ((z.2.val = z.1.a ∨ z.2.val = z.1.b) ∧
          (w.2.val = w.1.a ∨ w.2.val = w.1.b))) ∧
      ∀ x ∉ skeleton F, ∃ A ∈ F, connectedComponentIn (skeleton F)ᶜ x ⊆ A.core ∧
        closure (connectedComponentIn (skeleton F)ᶜ x) ⊆ A.carrier := by
  obtain ⟨F,h,hc,_⟩ := finiteDiskCover (S := S)
  have k := marks_suitable h
  exact ⟨F,marks F,h,hc,k,marks_subset _,arcs_finite h.finite k.finite,
    fun p => ⟨p.value_embedding k,p.open_avoids⟩,realize_quotient h.finite k,
    realize_fibers k,fun _ hx => component_in_disk hc hx⟩

end ComplexFiberBundle.Topology.Surfaces.DiskCuts
end
