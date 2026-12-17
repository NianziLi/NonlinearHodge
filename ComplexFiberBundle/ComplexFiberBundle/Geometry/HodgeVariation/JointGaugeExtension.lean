import ComplexFiberBundle.Geometry.HodgeVariation.JointGroupRegularity

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.BundleTypes
set_option maxHeartbeats 2400000
variable {S G Z κ η : Type*} [TopologicalSpace S] [Group G] [TopologicalSpace G]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]
variable {T : Type*} [TopologicalSpace T] {t₀ : T}
    {D : Charts S (Fin 2 → ℝ) κ} {H : Charts G Z η} {e : η}
    {P : T → Presentation D H}
    {L₀ : Type*} [NormedAddCommGroup L₀] [NormedSpace ℝ L₀]

namespace Family

variable (F : Family P t₀) (β : T → L₀)

/-- Overlaps smooth in the marked surface coordinates and the parameters. -/
def JointChanges : Prop :=
  ∀ i j p, p ∈ F.U i → p ∈ F.U j →
    JointAt D H β (fun q => (F.frame i q)⁻¹ * F.frame j q) p

def JointMatch (W : Set S) (N : Set T) (h : S × T → G) : Prop :=
  (∀ x ∈ W, h (x,t₀) = 1) ∧
  ∀ p : S × T, p.1 ∈ W → p.2 ∈ N →
    ∀ i, p ∈ F.U i → (p.1,t₀) ∈ F.U i → JointAt D H β (F.coord h i) p

def JointOver (K : Set S) : Prop :=
  ∃ (W : Set S) (N : Set T) (h : S × T → G), IsOpen W ∧ K ⊆ W ∧
    IsOpen N ∧ t₀ ∈ N ∧ F.JointMatch β W N h

variable {F β} {W V : Set S} {N L : Set T} {h k : S × T → G}

theorem JointMatch.glue (hh : F.JointMatch β W N h) (hk : F.JointMatch β V L k)
    (hw : IsOpen W) (hv : IsOpen V) (hl : IsOpen L) (hsub : L ⊆ N)
    (he : ∀ p : S × T, p.1 ∈ W → p.1 ∈ V → p.2 ∈ L → h p = k p) :
    ∃ f, F.JointMatch β (W ∪ V) L f := by
  classical
  let f := fun p : S × T => if p.1 ∈ W then h p else k p
  have loc (p : S × T) (hp : p.1 ∈ W ∪ V) (ht : p.2 ∈ L) :
      (p.1 ∈ W ∧ f =ᶠ[𝓝 p] h) ∨ (p.1 ∈ V ∧ f =ᶠ[𝓝 p] k) := by
    rcases hp with hw' | hv'
    · left
      refine ⟨hw',?_⟩
      filter_upwards [(continuousAt_fst (p := p)).eventually (hw.eventually_mem hw')] with q hq
      exact ite_eq_left hq
    · right
      refine ⟨hv',?_⟩
      filter_upwards [(continuousAt_fst (p := p)).eventually (hv.eventually_mem hv'),
        (continuousAt_snd (p := p)).eventually (hl.eventually_mem ht)] with q hq hq'
      dsimp only [f]
      split
      · exact he q ‹_› hq hq'
      · rfl
  refine ⟨f,?_,?_⟩
  · intro x hx
    dsimp only [f]
    split
    · exact hh.1 x ‹_›
    · exact hk.1 x (hx.resolve_left ‹_›)
  intro p hp ht
  have transfer {g : S × T → G} {A : Set S} {B : Set T}
      (hm : F.JointMatch β A B g) (ha : p.1 ∈ A) (hb : p.2 ∈ B) (eq : f =ᶠ[𝓝 p] g) :
      ∀ i, p ∈ F.U i → (p.1,t₀) ∈ F.U i → JointAt D H β (F.coord f i) p := by
    intro i hi hi'
    apply (hm.2 p ha hb i hi hi').congr
    filter_upwards [eq] with q hq
    simp only [coord,hq]
  rcases loc p hp ht with ⟨ha,eq⟩ | ⟨ha,eq⟩
  · exact transfer hh ha (hsub ht) eq
  · exact transfer hk ha ht eq

variable [IsTopologicalGroup G] [FiniteDimensional ℂ Z]


theorem jointMatch_of_chart (hg : ComplexSemisimple H e)
    (hc : F.JointChanges β) (i : S)
    (hi : V ×ˢ L ⊆ F.U i) (ht : t₀ ∈ L)
    (h0 : ∀ x ∈ V, k (x,t₀) = 1)
    (hk : ∀ p : S × T, p.1 ∈ V → p.2 ∈ L → JointAt D H β k p) :
    F.JointMatch β V L (fun p => F.frame i p * k p * (F.frame i (p.1,t₀))⁻¹) := by
  constructor
  · intro x hx
    simp [h0 x hx]
  intro p hv hl j hj hj'
  have a := hi (show p ∈ V ×ˢ L from ⟨hv,hl⟩)
  have b := hi (show (p.1,t₀) ∈ V ×ˢ L from ⟨hv,ht⟩)
  have l := hc j i p hj a
  have r := JointAt.freeze (p := p) t₀ (hc i j (p.1,t₀) b hj')
  apply (JointAt.mul hg (JointAt.mul hg l (hk p hv hl)) r).congr
  filter_upwards with q
  dsimp only [coord]
  group

/-- Extend the local coordinate of an old gauge to the next chart by
interpolating to identity. Compactness puts the entire overlap inside
a single neighborhood of 1 after shrinking the parameter set. -/
theorem JointMatch.cut (hg : ComplexSemisimple H e) (hc : F.JointChanges β) (hh : F.JointMatch β W N h)
    (i : S) (hi : closure V ×ˢ L ⊆ F.U i)
    (hV : IsCompact (closure V)) (ho : IsOpen L) (ht : t₀ ∈ L) (hn : L ⊆ N)
    {w : S → ℝ} (hw : ∀ x, SmoothRealAt D w x)
    (hw' : ∀ x, w x ∈ Icc (0 : ℝ) 1) (hs : tsupport w ⊆ W) :
    ∃ (L' : Set T) (k : S × T → G), IsOpen L' ∧ t₀ ∈ L' ∧ L' ⊆ L ∧
      F.JointMatch β V L' k ∧
      ∀ p : S × T, p.1 ∈ V → p.2 ∈ L' → w p.1 = 1 → h p = k p := by
  classical
  obtain ⟨B,hB,h1,ends,id1,hd⟩ := interpolate_joint_properties (b := β) D hg
  let g := F.coord h i
  have zero (x : S) (hx : x ∈ tsupport w) : g (x,t₀) = 1 := by
    simp [g,coord,hh.1 x (hs hx)]
  have key (p : S × T) (hv : p.1 ∈ closure V) (hl : p.2 ∈ L) (hx : p.1 ∈ tsupport w) :
      JointAt D H β g p := by
    have a : p ∈ F.U i := hi ⟨hv,hl⟩
    have b : (p.1,t₀) ∈ F.U i := hi ⟨hv,ht⟩
    exact hh.2 p (hs hx) (hn hl) i a b
  have tube : (closure V ∩ tsupport w) ×ˢ ({t₀} : Set T) ⊆ interior (g ⁻¹' B) := by
    rintro ⟨x,t⟩ ⟨⟨hx,hs'⟩,ht'⟩
    change t = t₀ at ht'
    subst t
    apply mem_interior_iff_mem_nhds.mpr
    exact (key (x,t₀) hx ht hs').1.preimage_mem_nhds (hB.mem_nhds (by
      rw [zero x hs']
      exact h1))
  obtain ⟨_,A,_,hA,hu,ha,hab⟩ := generalized_tube_lemma
    (hV.inter_right (isClosed_tsupport w)) isCompact_singleton isOpen_interior tube
  let L' := L ∩ A
  have ha' : t₀ ∈ L' := ⟨ht,ha (mem_singleton _)⟩
  have small (p : S × T) (hv : p.1 ∈ V) (hl : p.2 ∈ L') (hx : p.1 ∈ tsupport w) :
      g p ∈ B := by
    have a : p.1 ∈ closure V ∩ tsupport w := ⟨subset_closure hv,hx⟩
    change p ∈ g ⁻¹' B
    exact interior_subset (hab (show p ∈ _ ×ˢ A from ⟨hu a,hl.2⟩))
  let I := fun p : S × T => interpolate H e (g p) (w p.1)
  let b := fun p : S × T => if p.1 ∈ tsupport w then I p else 1
  have reg (p : S × T) (hv : p.1 ∈ V) (hl : p.2 ∈ L') :
      JointAt D H β b p := by
    by_cases hx : p.1 ∈ tsupport w
    · have hb := small p hv hl hx
      have c := key p (subset_closure hv) hl.1 hx
      have he : b =ᶠ[𝓝 p] I := by
        filter_upwards [c.1.eventually (hB.eventually_mem hb)] with q hq
        dsimp only [b]
        split
        · rfl
        · exact (show I q = 1 by
            dsimp only [I]
            rw [image_eq_zero_of_notMem_tsupport (show q.1 ∉ tsupport w from ‹_›)]
            exact (ends _ hq).1).symm
      exact (hd _ _ _ c (hw p.1) hb (hw' p.1)).congr he
    · have he : b =ᶠ[𝓝 p] (fun _ => 1) := by
        filter_upwards [(continuousAt_fst (p := p)).eventually
          ((isClosed_tsupport w).isOpen_compl.eventually_mem hx)] with q hq
        exact ite_eq_right hq
      exact (JointAt.one D H β p).congr he
  have b0 (x : S) (_ : x ∈ V) : b (x,t₀) = 1 := by
    dsimp only [b,I]
    split
    · rw [zero _ ‹_›,id1]
    · rfl
  have hi' : V ×ˢ L' ⊆ F.U i := fun _ hp => hi ⟨subset_closure hp.1,hp.2.1⟩
  refine ⟨L',_,ho.inter hA,ha',inter_subset_left,
    jointMatch_of_chart hg hc i hi' ha' b0 reg,?_⟩
  intro p hv hl hx
  have hs' : p.1 ∈ tsupport w := by
    by_contra hn'
    have z := image_eq_zero_of_notMem_tsupport hn'
    exact one_ne_zero (hx.symm.trans z)
  have hb : b p = g p := by
    dsimp only [b,I]
    rw [ite_eq_left hs',hx]
    exact (ends _ (small p hv hl hs')).2
  rw [hb]
  dsimp only [g,coord]
  group

end Family

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.BundleTypes
end
