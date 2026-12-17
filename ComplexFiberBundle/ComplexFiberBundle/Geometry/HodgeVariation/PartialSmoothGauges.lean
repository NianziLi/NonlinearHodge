import ComplexFiberBundle.Geometry.HodgeVariation.SmoothTypePresentation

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

/-- Local frames around the distinguished slice. It suffices for their
changes to be jointly continuous. On each slice the frames are smooth
relative to the chosen presentation of the actual bundle. -/
structure Family (P : T → Presentation D H) (t₀ : T) where
  U : S → Set (S × T)
  op : ∀ i, IsOpen (U i)
  mem : ∀ i, (i,t₀) ∈ U i
  frame : S → S × T → G
  joint : ∀ i j p, p ∈ U i → p ∈ U j →
    ContinuousAt (fun q => (frame i q)⁻¹ * frame j q) p
  smooth : ∀ i p, p ∈ U i →
    SmoothGroupAt D H (fun y => ((P p.2).frame p.1 y)⁻¹ * frame i (y,p.2)) p.1

namespace Family

variable (F : Family P t₀)

/-- Matrix in the same local family chart at t₀ and at t. -/
def coord (h : S × T → G) (i : S) (p : S × T) : G :=
  (F.frame i p)⁻¹ * h p * F.frame i (p.1,t₀)

/-- A partial isomorphism varying continuously in the parameter and
smooth in the surface variable on each slice. No regularity of the
pointwise trivializations used to write h is required. -/
def Matches (W : Set S) (N : Set T) (h : S × T → G) : Prop :=
  (∀ x ∈ W, h (x,t₀) = 1) ∧
  ∀ p : S × T, p.1 ∈ W → p.2 ∈ N →
    SmoothGroupAt D H
      (fun y => ((P p.2).frame p.1 y)⁻¹ * h (y,p.2) * (P t₀).frame p.1 y) p.1 ∧
    ∀ i, p ∈ F.U i → (p.1,t₀) ∈ F.U i → ContinuousAt (F.coord h i) p

def PartialOver (K : Set S) : Prop :=
  ∃ (W : Set S) (N : Set T) (h : S × T → G), IsOpen W ∧ K ⊆ W ∧
    IsOpen N ∧ t₀ ∈ N ∧ F.Matches W N h

variable {F} {W V : Set S} {N L : Set T} {h k : S × T → G}

theorem Matches.glue (hh : F.Matches W N h) (hk : F.Matches V L k)
    (hw : IsOpen W) (hv : IsOpen V) (hl : IsOpen L) (hsub : L ⊆ N)
    (he : ∀ p : S × T, p.1 ∈ W → p.1 ∈ V → p.2 ∈ L → h p = k p) :
    ∃ f, F.Matches (W ∪ V) L f := by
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
      (hm : F.Matches A B g) (ha : p.1 ∈ A) (hb : p.2 ∈ B) (eq : f =ᶠ[𝓝 p] g) :
      SmoothGroupAt D H
        (fun y => ((P p.2).frame p.1 y)⁻¹ * f (y,p.2) * (P t₀).frame p.1 y) p.1 ∧
      ∀ i, p ∈ F.U i → (p.1,t₀) ∈ F.U i → ContinuousAt (F.coord f i) p := by
    obtain ⟨hs,hc⟩ := hm.2 p ha hb
    refine ⟨hs.congr ?_,fun i hi hi' => (hc i hi hi').congr ?_⟩
    · have c : ContinuousAt (fun y : S => (y,p.2)) p.1 := by fun_prop
      filter_upwards [c.eventually eq] with y hy
      rw [hy]
    · filter_upwards [eq] with q hq
      simp only [coord,hq]
  rcases loc p hp ht with ⟨ha,eq⟩ | ⟨ha,eq⟩
  · exact transfer hh ha (hsub ht) eq
  · exact transfer hk ha ht eq

variable [IsTopologicalGroup G] [FiniteDimensional ℂ Z]

theorem Matches.smooth_coord (hg : ComplexSemisimple H e) (hh : F.Matches W N h)
    (i : S) (p : S × T) (hw : p.1 ∈ W) (hn : p.2 ∈ N)
    (hi : p ∈ F.U i) (hi' : (p.1,t₀) ∈ F.U i) :
    SmoothGroupAt D H (fun y => F.coord h i (y,p.2)) p.1 := by
  have a := SmoothGroupAt.inv hg (F.smooth i p hi)
  have b := (hh.2 p hw hn).1
  have c := F.smooth i (p.1,t₀) hi'
  apply (SmoothGroupAt.mul hg (SmoothGroupAt.mul hg a b) c).congr
  filter_upwards with y
  dsimp only [coord]
  group

theorem matches_of_chart (hg : ComplexSemisimple H e) (i : S)
    (hi : V ×ˢ L ⊆ F.U i) (ht : t₀ ∈ L)
    (h0 : ∀ x ∈ V, k (x,t₀) = 1)
    (hk : ∀ p : S × T, p.1 ∈ V → p.2 ∈ L →
      ContinuousAt k p ∧ SmoothGroupAt D H (fun y => k (y,p.2)) p.1) :
    F.Matches V L (fun p => F.frame i p * k p * (F.frame i (p.1,t₀))⁻¹) := by
  constructor
  · intro x hx
    simp [h0 x hx]
  intro p hv hl
  have a := hi (show p ∈ V ×ˢ L from ⟨hv,hl⟩)
  have b := hi (show (p.1,t₀) ∈ V ×ˢ L from ⟨hv,ht⟩)
  obtain ⟨c,s⟩ := hk p hv hl
  constructor
  · have l := F.smooth i p a
    have r := SmoothGroupAt.inv hg (F.smooth i (p.1,t₀) b)
    apply (SmoothGroupAt.mul hg (SmoothGroupAt.mul hg l s) r).congr
    filter_upwards with y
    group
  intro j hj hj'
  have l := F.joint j i p hj a
  have r := (F.joint i j (p.1,t₀) b hj').comp (x := p) (f := fun q : S × T => (q.1,t₀))
    (show ContinuousAt (fun q : S × T => (q.1,t₀)) p by fun_prop)
  apply ((l.mul c).mul r).congr
  filter_upwards with q
  simp only [coord,Function.comp_apply,Pi.mul_apply]
  group

end Family

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.BundleTypes
end
