import NonlinearBKNMorphism.Geometry.AssociatedBundles.RelativeHolomorphicityOfAssociatedLifts

/-!
# Product charts on the associated quotient

Each actual principal section induces an open partial homeomorphism
from the orbit quotient over its domain to a product. Its fiber
coordinate agrees with the fiberwise bijection of the principal
bundle, and chart changes act by the principal transition function.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology
open NonlinearHodge.PaperGeometry
open NzLean.ComplexGeometry.AssociatedBundle

namespace NonlinearBKNMorphism.Subfibrations.Associated

universe u

variable {S G : ComplexManifold.{u}} {P E : Type u}
    [Group G.carrier]
    [NormedSpace ℝ S.model] [IsScalarTower ℝ ℂ S.model]
    [NormedSpace ℝ G.model] [IsScalarTower ℝ ℂ G.model]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace P] [ChartedSpace E P]
    (D : Principal S G P E) (Y : ComplexManifold.{u}) [MulAction G.carrier Y.carrier]


theorem quotientMap : Topology.IsQuotientMap
    (fun z : P × Y.carrier => q D Y z.1 z.2) :=
  isQuotientMap_quotient_mk' (s := orbit D Y)

theorem continuous_projection : Continuous (f D Y) := by
  apply (quotientMap D Y).continuous_iff.mpr
  exact D.smoothProj.continuous.comp continuous_fst

variable {s : S.carrier} (c : Frame D s)

theorem coord_sec_one (t : S.carrier) (ht : t ∈ c.dom) : c.coord (c.sec t) = 1 := by
  simpa only [D.right_one] using c.coord_sec t ht 1

theorem coord_right (p : P) (hp : D.proj p ∈ c.dom) (g : G.carrier) :
    c.coord (D.right p g) = c.coord p * g := by
  have h := c.coord_sec (D.proj p) hp (c.coord p * g)
  rw [← D.right_mul,c.recover p hp] at h
  exact h

def readFiber (x : Total D Y) : Y.carrier := c.coord x.out.1 • x.out.2

theorem readFiber_mk (p : P) (y : Y.carrier) (hp : D.proj p ∈ c.dom) :
    readFiber D Y c (q D Y p y) = c.coord p • y := by
  let z := q D Y p y
  have he : Quotient.mk (orbit D Y) (p,y) = Quotient.mk (orbit D Y) z.out :=
    z.out_eq.symm
  obtain ⟨g,hg,hy⟩ := Quotient.exact he
  change D.right p g = z.out.1 at hg
  change g • z.out.2 = y at hy
  change c.coord z.out.1 • z.out.2 = _
  rw [← hg,coord_right D c p hp,mul_smul,hy]

theorem readFiber_section (t : S.carrier) (y : Y.carrier) (ht : t ∈ c.dom) :
    readFiber D Y c (q D Y (c.sec t) y) = y := by
  rw [readFiber_mk D Y c _ _ (by rw [c.over t ht]; exact ht),
    coord_sec_one D c t ht,one_smul]

theorem readFiber_trivialize (x : Fiber D Y s) :
    readFiber D Y c x.val = (trivialize D Y s c).symm x := by
  obtain ⟨y,rfl⟩ := (trivialize D Y s c).surjective x
  rw [Equiv.symm_apply_apply]
  exact readFiber_section D Y c s y c.mem


variable (ha : HolomorphicAction G Y)

include ha in
theorem readFiber_continuous :
    ContinuousOn (readFiber D Y c) (f D Y ⁻¹' c.dom) := by
  apply ((quotientMap D Y).continuousOn_isOpen_iff
    (c.open_dom.preimage (continuous_projection D Y))).mpr
  have h : ContinuousOn (fun z : P × Y.carrier => c.coord z.1 • z.2)
      ((D.proj ∘ Prod.fst) ⁻¹' c.dom) :=
    ha.continuous.comp_continuousOn
      ((c.smooth_coord.continuousOn.comp continuous_fst.continuousOn
        (fun _ h => h)).prodMk continuous_snd.continuousOn)
  exact h.congr fun z hz => readFiber_mk D Y c z.1 z.2 hz

def chart (ha : HolomorphicAction G Y) : OpenPartialHomeomorph (Total D Y) (S.carrier × Y.carrier) where
  toFun x := (f D Y x,readFiber D Y c x)
  invFun z := q D Y (c.sec z.1) z.2
  source := f D Y ⁻¹' c.dom
  target := c.dom ×ˢ univ
  map_source' := fun _ hx => ⟨hx,mem_univ _⟩
  map_target' := by
    intro z hz
    change D.proj (c.sec z.1) ∈ c.dom
    rw [c.over _ hz.1]
    exact hz.1
  left_inv' := by
    intro x hx
    obtain ⟨⟨p,y⟩,rfl⟩ := Quotient.exists_rep x
    change D.proj p ∈ c.dom at hx
    change q D Y (c.sec (D.proj p)) (readFiber D Y c (q D Y p y)) = q D Y p y
    rw [readFiber_mk D Y c _ _ hx]
    exact Quotient.sound ⟨c.coord p,c.recover p hx,rfl⟩
  right_inv' := by
    intro z hz
    exact Prod.ext (c.over _ hz.1) (readFiber_section D Y c _ _ hz.1)
  open_source := c.open_dom.preimage (continuous_projection D Y)
  open_target := c.open_dom.prod isOpen_univ
  continuousOn_toFun := (continuous_projection D Y).continuousOn.prodMk
    (readFiber_continuous D Y c ha)
  continuousOn_invFun := by
    have h : ContinuousOn (@Prod.fst S.carrier Y.carrier) (c.dom ×ˢ univ) :=
      continuous_fst.continuousOn
    exact (quotientMap D Y).continuous.comp_continuousOn
      ((c.smooth_sec.continuousOn.comp h (fun _ h => h.1)).prodMk continuous_snd.continuousOn)


theorem chart_base (x : Total D Y) : (chart D Y c ha x).1 = f D Y x := rfl

theorem chart_symm (t : S.carrier) (y : Y.carrier) :
    (chart D Y c ha).symm (t,y) = q D Y (c.sec t) y := rfl

theorem chart_quotient (p : P) (y : Y.carrier) (hp : D.proj p ∈ c.dom) :
    chart D Y c ha (q D Y p y) = (D.proj p,c.coord p • y) :=
  Prod.ext rfl (readFiber_mk D Y c p y hp)

theorem chart_transition {t : S.carrier} (d : Frame D t)
    (z : S.carrier × Y.carrier) (hc : z.1 ∈ c.dom) (hd : z.1 ∈ d.dom) :
    chart D Y d ha ((chart D Y c ha).symm z) = (z.1,d.coord (c.sec z.1) • z.2) := by
  have he := c.over z.1 hc
  rw [chart_symm,chart_quotient D Y d ha _ _ (by rwa [he]),he]

theorem chart_transition_germ {t : S.carrier} (d : Frame D t)
    (z : S.carrier × Y.carrier) (hc : z.1 ∈ c.dom) (hd : z.1 ∈ d.dom) :
    (chart D Y d ha) ∘ (chart D Y c ha).symm =ᶠ[𝓝 z]
      fun w => (w.1,d.coord (c.sec w.1) • w.2) := by
  filter_upwards [continuous_fst.continuousAt.eventually
    ((c.open_dom.inter d.open_dom).eventually_mem ⟨hc,hd⟩)] with w hw
  exact chart_transition D Y c ha d w hw.1 hw.2

theorem projection_surjective [Nonempty Y.carrier] : Function.Surjective (f D Y) := by
  intro t
  obtain ⟨i⟩ := D.charts t
  obtain ⟨y⟩ := ‹Nonempty Y.carrier›
  exact ⟨q D Y (i.sec t) y,i.over t i.mem⟩

include ha in
theorem hausdorff : T2Space (Total D Y) := by
  apply t2Space_iff_disjoint_nhds.mpr
  intro x y hxy
  by_contra hn
  have : (𝓝 x ⊓ 𝓝 y).NeBot := neBot_iff.mpr (by simpa [disjoint_iff] using hn)
  have hp : f D Y x = f D Y y :=
    tendsto_nhds_unique (l := 𝓝 x ⊓ 𝓝 y)
      (((continuous_projection D Y).continuousAt (x := x)).tendsto.mono_left inf_le_left)
      (((continuous_projection D Y).continuousAt (x := y)).tendsto.mono_left inf_le_right)
  obtain ⟨i⟩ := D.charts (f D Y x)
  let e := chart D Y i ha
  have hx : x ∈ e.source := i.mem
  have hy : y ∈ e.source := show f D Y y ∈ i.dom by rw [← hp]; exact i.mem
  exact hxy (e.injOn hx hy
    (tendsto_nhds_unique (l := 𝓝 x ⊓ 𝓝 y) ((e.continuousAt hx).tendsto.mono_left inf_le_left)
      ((e.continuousAt hy).tendsto.mono_left inf_le_right)))

include ha in
theorem secondCountable : SecondCountableTopology (Total D Y) := by
  let C := fun s => (D.charts s).some
  obtain ⟨T,ht,hT⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun s => (C s).dom) (fun s => (C s).open_dom)
  let U (p : T) := (chart D Y (C p.val) ha).source
  have := ht.to_subtype
  have : ∀ p : T, SecondCountableTopology (U p) :=
    fun p => (chart D Y (C p.val) ha).toHomeomorphSourceTarget.secondCountableTopology
  apply TopologicalSpace.secondCountableTopology_of_countable_cover
    (U := U) (fun p => (chart D Y (C p.val) ha).open_source)
  apply eq_univ_of_forall
  intro x
  have hx : f D Y x ∈ ⋃ s ∈ T, (C s).dom := by
    rw [hT]
    exact mem_iUnion.mpr ⟨f D Y x,(C _).mem⟩
  obtain ⟨s,hs,hxs⟩ := mem_iUnion₂.mp hx
  exact mem_iUnion.mpr ⟨⟨s,hs⟩,hxs⟩

end NonlinearBKNMorphism.Subfibrations.Associated
