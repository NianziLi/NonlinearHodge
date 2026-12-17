import ComplexFiberBundle.Geometry.AssociatedBundles.HolomorphicPrincipalGluing

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
open NonlinearHodge.PaperGeometry NonlinearHodge.PaperGeometry.FlatCharts
open NzLean.ComplexGeometry.AssociatedBundle NzLean.ComplexGeometry.Theorem237

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

namespace ComplexFiberBundle.Geometry.AssociatedBundles.VerticalFields
namespace Reduction

variable {R S G Y : ComplexManifold.{0}} [Group G.carrier]
  [MulAction G.carrier Y.carrier]
  (P : PrincipalGeometry R S G) (D : EffectiveGroup G Y)

/-! The projected bundle and the orbit space agree over the base.
The quotient map is holomorphic, onto, and locally split in the
projected trivializations. -/

abbrev index (x : R.carrier) := P.projection.toFun x

theorem frameLabel (i : S.carrier) (x : R.carrier)
    (hi : index P x ∈ (baseCover P).U i) :
    (P.right (P.chart i x).2).toFun (frameAt P i (index P x)) = x := by
  let s := index P x
  let y := frameAt P i s
  have he : index P y = s := frame_over P i s hi
  have hy : y ∈ (P.chart i).source := chart_source P i y
    (show index P y ∈ (baseCover P).U i from he.symm ▸ hi)
  let g := (P.chart i x).2
  have h : (P.right g).toFun y ∈ (P.chart i).source := chart_source P i _
    (by rw [P.right_over]; exact (P.chart i).mem_source.mp hy)
  have hx := chart_source P i x hi
  apply (P.chart i).toOpenPartialHomeomorph.injOn h hx
  apply Prod.ext
  · exact ((P.chart i).proj_toFun _ h).trans ((P.right_over g y).trans
      (he.trans ((P.chart i).proj_toFun _ hx).symm))
  · change (P.chart i ((P.right g).toFun y)).2 = g
    rw [P.right_label i y hy g]
    change (P.chart i (frameAt P i s)).2 * g = _
    rw [frame_chart P i s hi,one_mul]

def image (x : R.carrier) : Total P D :=
  ⟨index P x,D.q (P.chart (index P x) x).2⟩

lemma image_chart (i : S.carrier) (x : R.carrier) (hi : x ∈ (P.chart i).source) :
    tab P D i (image P D x) = (index P x,D.q (P.chart i x).2) := by
  let s := index P x
  have hs : s ∈ (baseCover P).U s := (baseCover P).center _
  have he := chart_source P i (frameAt P s s)
    (by rw [frame_over P s s hs]; exact (P.chart i).mem_source.mp hi)
  have hf := P.right_label i _ he (P.chart s x).2
  rw [frameLabel P s x hs] at hf
  change (s,D.q (transG P s i s) * D.q (P.chart s x).2) = _
  rw [hf,map_mul]
  rfl

lemma image_right (x : R.carrier) (g : G.carrier) :
    image P D ((P.right g).toFun x) = rightTranslate P D (D.q g) (image P D x) := by
  let i := index P x
  let y := (P.right g).toFun x
  have he : index P y = i := P.right_over _ _
  have hi : x ∈ (P.chart i).source := chart_source P i x ((baseCover P).center _)
  have hy : y ∈ (P.chart i).source := chart_source P i _
    (show index P y ∈ (baseCover P).U i from he.symm ▸ (baseCover P).center i)
  have ha : image P D y ∈ (tab P D i).source := (P.chart i).mem_source.mp hy
  have hb : rightTranslate P D (D.q g) (image P D x) ∈ (tab P D i).source :=
    (baseCover P).center i
  apply (tab P D i).injOn ha hb
  rw [rightLabel, image_chart P D i y hy, image_chart P D i x hi, he, P.right_label i x hi g,
      map_mul]

local instance projCharts : ChartedSpace (ProdModel S D.H) (Total P D) := totalCharts P D

lemma image_hol : MDifferentiable (modelI R) 𝓘(ℂ,ProdModel S D.H) (image P D) := by
  intro x
  let i := index P x
  have hi : x ∈ (P.chart i).source := chart_source P i x ((baseCover P).center _)
  have h := P.forward i x hi
  have hf : MDifferentiableAt (modelI R) (productI S D.H)
      (fun z => (index P z,D.q (P.chart i z).2)) x :=
    (P.projection.holomorphic _).prodMk
      ((D.hol _).comp _ (mdifferentiableAt_snd.comp x h))
  have ht : (index P x,D.q (P.chart i x).2) ∈ (tab P D i).target :=
    ⟨(baseCover P).center i,trivial⟩
  refine ((tabInverse P D i _ ht).comp x hf).congr_of_eventuallyEq ?_
  filter_upwards [(P.chart i).open_source.mem_nhds hi] with z hz
  have h' : image P D z ∈ (tab P D i).source := (P.chart i).mem_source.mp hz
  exact ((tab P D i).left_inv h').symm.trans
    (congrArg (tab P D i).symm (image_chart P D i z hz))


/-- A representative in frame i. The base point is held fixed. -/
def representative (i s : S.carrier) (g : G.carrier) :=
  (P.chart i).toOpenPartialHomeomorph.symm (s,g)

lemma image_representative (i s : S.carrier) (g : G.carrier)
    (hi : s ∈ (baseCover P).U i) :
    image P D (representative P i s g) = (tab P D i).symm (s,D.q g) := by
  let a := (P.chart i).toOpenPartialHomeomorph
  have ht : (s,g) ∈ a.target := (P.chart i).mem_target.mpr hi
  let x := representative P i s g
  have hx : x ∈ (P.chart i).source := a.symm.map_source ht
  have hh := image_chart P D i x hx
  have e : P.chart i x = (s,g) := a.right_inv ht
  have proj : index P x = s := ((P.chart i).proj_toFun x hx).symm.trans (congrArg Prod.fst e)
  rw [proj,e] at hh
  have hs : image P D x ∈ (tab P D i).source := (P.chart i).mem_source.mp hx
  exact ((tab P D i).left_inv hs).symm.trans (congrArg (tab P D i).symm hh)

theorem onto : Function.Surjective (image P D) := by
  intro z
  let i := z.1
  have hi : i ∈ (baseCover P).U i := (baseCover P).center _
  obtain ⟨g,hg⟩ := D.onto (tab P D i z).2
  refine ⟨representative P i i g,?_⟩
  rw [image_representative P D i i g hi,hg]
  exact (tab P D i).left_inv (show z ∈ (tab P D i).source from hi)

/-- Exactly the ineffective subgroup, not the whole structure group,
is divided out. -/
theorem fibers (x w : R.carrier) : image P D x = image P D w ↔
    ∃ g : G.carrier, (∀ y : Y.carrier, g • y = y) ∧ (P.right g).toFun x = w := by
  constructor
  · intro e
    let i := index P x
    have h : index P x = index P w := congrArg (core P D).proj e
    have hi : i ∈ (baseCover P).U i := (baseCover P).center _
    have hx := chart_source P i x hi
    have hw := chart_source P i w (show index P w ∈ (baseCover P).U i from h ▸ hi)
    have hs := congrArg (tab P D i) e
    rw [image_chart P D i _ hx,image_chart P D i _ hw] at hs
    have hq : D.q (P.chart i x).2 = D.q (P.chart i w).2 := congrArg Prod.snd hs
    let g := (P.chart i x).2⁻¹ * (P.chart i w).2
    refine ⟨g,(D.kernel _).mp ?_,?_⟩
    · simp only [g,map_mul,map_inv,hq,inv_mul_cancel]
    · have ht := chart_source P i ((P.right g).toFun x)
        (by rw [P.right_over]; exact hi)
      apply (P.chart i).toOpenPartialHomeomorph.injOn ht hw
      apply Prod.ext
      · exact ((P.chart i).proj_toFun _ ht).trans ((P.right_over g x).trans
          (h.trans ((P.chart i).proj_toFun _ hw).symm))
      · change (P.chart i ((P.right g).toFun x)).2 = (P.chart i w).2
        rw [P.right_label i x hx g]
        exact mul_inv_cancel_left _ _
  · rintro ⟨g,hg,rfl⟩
    rw [image_right,(D.kernel _).mpr hg]
    change image P D x = (⟨index P x,D.q (P.chart (index P x) x).2 * 1⟩ : Total P D)
    exact congrArg (fun a : D.H.carrier => (⟨index P x,a⟩ : Total P D))
      (mul_one (D.q (P.chart (index P x) x).2)).symm

/-- Pull a section of the quotient group back over a whole-fiber
trivialization. This also identifies the quotient topology. -/
theorem localSection (x : R.carrier) :
    ∃ σ : Total P D → R.carrier, σ (image P D x) = x ∧
    ∀ᶠ z in 𝓝 (image P D x), image P D (σ z) = z ∧
      MDifferentiableAt 𝓘(ℂ,ProdModel S D.H) (modelI R) σ z := by
  let i := index P x
  let g := (P.chart i x).2
  let a := tab P D i
  have hi : x ∈ (P.chart i).source := chart_source P i x ((baseCover P).center _)
  have e : a (image P D x) = (i,D.q g) := image_chart P D i x hi
  have ha : image P D x ∈ a.source := (baseCover P).center i
  obtain ⟨U,s,hU,hg,hsg,hs⟩ := D.local_sections g
  let F (z : Total P D) := ((a z).1, s (a z).2)
  let σ := (P.chart i).toOpenPartialHomeomorph.symm ∘ F
  refine ⟨σ,?_,?_⟩
  · have hF : F (image P D x) = P.chart i x := by
      unfold F
      rw [e]
      exact Prod.ext ((P.chart i).proj_toFun x hi).symm hsg
    exact (congrArg (P.chart i).toOpenPartialHomeomorph.symm hF).trans
      ((P.chart i).toOpenPartialHomeomorph.left_inv hi)
  have hu : ∀ᶠ z in 𝓝 (image P D x), (a z).2 ∈ U :=
    (a.continuousAt ha).snd.eventually_mem (hU.mem_nhds (by rw [e]; exact hg))
  filter_upwards [a.open_source.mem_nhds ha,hu] with z hz hzu
  have hb : (a z).1 ∈ (baseCover P).U i := hz
  constructor
  · change image P D (representative P i (a z).1 (s (a z).2)) = z
    rw [image_representative P D i _ _ hb,(hs _ hzu).1]
    exact a.left_inv hz
  · have ht : F z ∈ (P.chart i).target := (P.chart i).mem_target.mpr hb
    have hd := tabForward P D i z hz
    have dF : MDifferentiableAt 𝓘(ℂ,ProdModel S D.H) (productI S G) F z :=
      (mdifferentiableAt_fst.comp z hd).prodMk
        ((hs _ hzu).2.comp z (mdifferentiableAt_snd.comp z hd))
    exact (P.inverse i _ ht).comp z dF

/-- A projected principal bundle with its holomorphic orbit map.
All clauses refer directly to PrincipalGeometry, including the
effective transition functions and exact kernel orbits. -/
def Presents (T : ComplexManifold.{0}) (Q : PrincipalGeometry T S D.H)
    (p : R.carrier → T.carrier) : Prop :=
  MDifferentiable (modelI R) (modelI T) p ∧ Function.Surjective p ∧
  (∀ x, Q.projection.toFun (p x) = P.projection.toFun x) ∧
  (∀ x g, p ((P.right g).toFun x) = (Q.right (D.q g)).toFun (p x)) ∧
  (∀ x w, p x = p w ↔
    ∃ g : G.carrier, (∀ y : Y.carrier, g • y = y) ∧ (P.right g).toFun x = w) ∧
  (∀ x, ∃ σ : T.carrier → R.carrier, σ (p x) = x ∧
    ∀ᶠ z in 𝓝 (p x), p (σ z) = z ∧ MDifferentiableAt (modelI T) (modelI R) σ z) ∧
  (baseCover Q).U = (baseCover P).U ∧
  (∀ i x, x ∈ (P.chart i).source →
    Q.chart i (p x) = (P.projection.toFun x,D.q (P.chart i x).2)) ∧
  (∀ i j s, s ∈ (baseCover P).U i → s ∈ (baseCover P).U j →
    transG Q i j s = D.q (transG P i j s))

theorem presentsEffective :
    Presents P D (space P D) (bundle P D) (image P D) :=
  ⟨image_hol P D,onto P D,fun _ => rfl,image_right P D,fibers P D,
    localSection P D,domain_eq P D,image_chart P D,label_change P D⟩

end Reduction
end ComplexFiberBundle.Geometry.AssociatedBundles.VerticalFields
end
