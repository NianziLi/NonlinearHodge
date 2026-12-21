import NonlinearBKNMorphism.Geometry.HodgeVariation.MarkedTotalClassMap
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

open Filter Topology Set TopologicalSpace NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open scoped Manifold ContDiff ContinuousMap
noncomputable section
namespace ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.MarkedClassification
open MarkedGluing MarkedPoints MarkedPatch MarkedAtlas

universe u v

variable {S : Type v} [TopologicalSpace S] [ChartedSpace Plane S] {o : SurfaceOrientation S}
  {W V : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
  [NormedAddCommGroup V] [NormedSpace ℂ V]
  {B T : Type*} [TopologicalSpace B] [TopologicalSpace T]
  [ChartedSpace W B] [ChartedSpace V T] [IsManifold 𝓘(ℝ,W) ∞ B]
  {Y Z : Type u} [TopologicalSpace Y] [TopologicalSpace Z]
  {p : Y → B} {q : Z → T}
  [∀ z, ChartedSpace ℂ (Fiber p z)] [∀ t, ChartedSpace ℂ (Fiber q t)]
  {m : ∀ z, S ≃ₜ Fiber p z} {n : ∀ t, S ≃ₜ Fiber q t}
  {x : B} {y : T} {f : Fiber p x ≃ₜ Fiber q y}

variable {K L ι : Type*} [NormedAddCommGroup K] [NormedSpace ℂ K]
  [NormedAddCommGroup L] [NormedSpace ℂ L] [ChartedSpace K Y] [ChartedSpace L Z]
  {F : ι → Patch.{u,v} V o} [∀ i, ChartedSpace L (F i).X]

variable (hx : ∀ z, ComplexAtlas (Fiber p z)) (h : LocalInduction W K L m F)
  [TopologicalSpace (TotalSpace.{u,v} o)] [ChartedSpace L (TotalSpace.{u,v} o)]
  (hF : ∀ i a, LocalModel L (chartPoint (F i) a))

include hF in
theorem image_holomorphic (hp : Continuous p) :
    ContMDiff 𝓘(ℂ,K) 𝓘(ℂ,L) 1 (image hx h) := by
  intro y
  obtain ⟨i,_,_,_,H,_⟩ := h (p y)
  apply (((hF i (initial H.E)).1 _).comp y (H.hol y H.E.mem)).congr_of_eventuallyEq
  filter_upwards [hp.continuousAt.eventually (local_image hx h (p y) i H)] with z hz
  exact hz z rfl

def InverseGerms (W K L : Type*) {Z : Type*} [TopologicalSpace Z] [NormedAddCommGroup W] [NormedSpace ℂ W]
    [NormedAddCommGroup K] [NormedSpace ℂ K] [NormedAddCommGroup L] [NormedSpace ℂ L]
    [ChartedSpace W B] [ChartedSpace K Y] [ChartedSpace L Z]
    (p : Y → B) (k : Y → Z) : Prop :=
  ∀ y, ∃ G : B × Z → Y, ∀ᶠ w in 𝓝 (p y,k y),
    ContMDiffAt ((𝓘(ℂ,W)).prod (𝓘(ℂ,L))) 𝓘(ℂ,K) 1 G w ∧
    ∀ z, (p z,k z) = w → G w = z

include hF in
theorem inverse_germs [CompactSpace S] [T2Space S] {g : ℕ} (hg : HasGenus S g) (h2 : 2 ≤ g) :
    InverseGerms W K L p (image hx h) := by
  intro y
  obtain ⟨i,_,_,_,H,hH⟩ := h (p y)
  let a := initial H.E
  have hi := chartPoint_injective hg h2 (F i) a
  obtain ⟨G,hG⟩ := hH y rfl
  obtain ⟨r,hr,hr'⟩ := (hF i a).2 (H.map y)
  have he := local_image hx h (p y) i H
  have hy : image hx h y = chartPoint (F i) a (H.map y) := he.self_of_nhds y rfl
  let R := fun z : B × TotalSpace.{u,v} o => (z.1,r z.2)
  have hc : ContinuousAt R (p y,image hx h y) := by
    rw [hy]
    exact continuousAt_fst.prodMk (hr'.self_of_nhds.1.continuousAt.comp (g := r)
      (f := (Prod.snd : B × TotalSpace.{u,v} o → _)) (x := (p y,chartPoint (F i) a (H.map y))) continuousAt_snd)
  have ht : Tendsto R (𝓝 (p y,image hx h y)) (𝓝 (p y,H.map y)) := by
    have hk : R (p y,image hx h y) = (p y,H.map y) := by
      change (p y,r (image hx h y)) = _
      rw [hy,hr]
    exact hk ▸ hc.tendsto
  have hu : Tendsto (Prod.snd : B × TotalSpace.{u,v} o → _)
      (𝓝 (p y,image hx h y)) (𝓝 (chartPoint (F i) a (H.map y))) := by
    rw [← hy]
    exact continuousAt_snd.tendsto
  refine ⟨G ∘ R,?_⟩
  filter_upwards [ht.eventually hG, hu.eventually hr',
    (continuousAt_fst (p := (p y,image hx h y))).eventually he] with w hw hwr hw'
  refine ⟨hw.1.comp w ?_,?_⟩
  · exact contMDiff_fst.contMDiffAt.prodMk (hwr.1.comp w contMDiff_snd.contMDiffAt)
  · intro z hz
    apply hw.2
    have hzw : p z = w.1 := congrArg Prod.fst hz
    refine Prod.ext hzw (hi ?_)
    exact (hw' z hzw).symm.trans ((congrArg Prod.snd hz).trans hwr.2.symm)

end ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.MarkedClassification
end


open Filter Topology Set TopologicalSpace NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open scoped Manifold ContDiff ContinuousMap
noncomputable section
namespace ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.MarkedClassification
open MarkedGluing MarkedPoints MarkedPatch MarkedAtlas


variable {S : Type v} [TopologicalSpace S] [ChartedSpace Plane S] {o : SurfaceOrientation S}
  {W V : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
  [NormedAddCommGroup V] [NormedSpace ℂ V]
  {B T : Type*} [TopologicalSpace B] [TopologicalSpace T]
  [ChartedSpace W B] [ChartedSpace V T] [IsManifold 𝓘(ℝ,W) ∞ B]
  {Y Z : Type u} [TopologicalSpace Y] [TopologicalSpace Z]
  {p : Y → B} {q : Z → T}
  [∀ z, ChartedSpace ℂ (Fiber p z)] [∀ t, ChartedSpace ℂ (Fiber q t)]
  {m : ∀ z, S ≃ₜ Fiber p z} {n : ∀ t, S ≃ₜ Fiber q t}
  {x : B} {y : T} {f : Fiber p x ≃ₜ Fiber q y}

variable {K L ι : Type*} [NormedAddCommGroup K] [NormedSpace ℂ K]
  [NormedAddCommGroup L] [NormedSpace ℂ L] [ChartedSpace K Y] [ChartedSpace L Z]
  {F : ι → Patch.{u,v} V o} [∀ i, ChartedSpace L (F i).X]

/-- The pullback of the restricted pointed quotient is the same set as
the pullback of the full pointed quotient on maps into smooth classes. -/
def unrestricted (φ : B → ↥(smoothClasses.{u,v} o)) :
    Pullback (base o) φ ≃ Pullback (forget o) (Subtype.val ∘ φ) where
  toFun w := ⟨(w.val.1,w.val.2.val),congrArg Subtype.val w.property⟩
  invFun w := ⟨(w.val.1,⟨w.val.2,show forget o w.val.2 ∈ smoothClasses o by
    rw [w.property]; exact (φ w.val.1).property⟩),Subtype.ext w.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable [TopologicalSpace (TotalSpace.{u,v} o)] [ChartedSpace L (TotalSpace.{u,v} o)]

/-- Holomorphicity into a pullback and ambient holomorphic germs for
the inverse, with the original marked comparison on every fiber. -/
def MarkedIso (W K L : Type*) [NormedAddCommGroup W] [NormedSpace ℂ W]
    [NormedAddCommGroup K] [NormedSpace ℂ K] [NormedAddCommGroup L] [NormedSpace ℂ L]
    [ChartedSpace W B] [ChartedSpace K Y] [ChartedSpace L (TotalSpace.{u,v} o)]
    (hx : ∀ z, ComplexAtlas (Fiber p z)) (m : ∀ z, S ≃ₜ Fiber p z)
    (φ : B → ↥(smoothClasses.{u,v} o)) (e : Y ≃ₜ Pullback (base o) φ) : Prop :=
  Matches o hx m (Subtype.val ∘ φ) (e.toEquiv.trans (unrestricted φ)) ∧
  ContMDiff 𝓘(ℂ,K) ((𝓘(ℂ,W)).prod (𝓘(ℂ,L))) 1 (fun y => (e y).val) ∧
  ∀ w : Pullback (base o) φ, ∃ G : B × TotalSpace.{u,v} o → Y,
    (∀ᶠ x in 𝓝 w.val, ContMDiffAt ((𝓘(ℂ,W)).prod (𝓘(ℂ,L))) 𝓘(ℂ,K) 1 G x) ∧
    ∀ᶠ z in 𝓝 w, G z.val = e.symm z

variable (hx : ∀ z, ComplexAtlas (Fiber p z)) (h : LocalInduction W K L m F)
  [CompactSpace S] [T2Space S] {g : ℕ}

theorem existence_iso (hg : HasGenus S g) (h2 : 2 ≤ g)
    (hp : ContMDiff 𝓘(ℂ,K) 𝓘(ℂ,W) 1 p)
    (hF : ∀ i a, LocalModel L (chartPoint (F i) a)) :
    ∃ e, MarkedIso W K L hx m (value hx h.baseInduced) e := by
  let φ := value hx h.baseInduced
  let e := Equiv.ofBijective _ (toTotal_bijective hx h hg h2)
  have he (y : Y) : (e y).val = (p y,image hx h y) := rfl
  have hf : ContMDiff 𝓘(ℂ,K) ((𝓘(ℂ,W)).prod (𝓘(ℂ,L))) 1 (fun y => (e y).val) :=
    hp.prodMk (image_holomorphic hx h hF hp.continuous)
  have hi (w : Pullback (base o) φ) : ∃ G : B × TotalSpace.{u,v} o → Y,
      (∀ᶠ x in 𝓝 w.val, ContMDiffAt ((𝓘(ℂ,W)).prod (𝓘(ℂ,L))) 𝓘(ℂ,K) 1 G x) ∧
      ∀ᶠ z in 𝓝 w, G z.val = e.symm z := by
    obtain ⟨y,rfl⟩ := e.surjective w
    obtain ⟨G,hG⟩ := inverse_germs hx h hF hg h2 y
    refine ⟨G,hG.mono (fun _ h => h.1),?_⟩
    filter_upwards [(continuous_subtype_val.continuousAt (x := e y)).eventually hG] with z hz
    exact hz.2 (e.symm z) ((he _).symm.trans (congrArg Subtype.val (e.apply_symm_apply z)))
  have hinv : Continuous e.symm := by
    rw [continuous_iff_continuousAt]
    intro z
    obtain ⟨G,hG,heq⟩ := hi z
    exact (hG.self_of_nhds.continuousAt.comp
      (f := Subtype.val) (g := G) continuous_subtype_val.continuousAt).congr heq
  let k : Y ≃ₜ Pullback (base o) φ :=
    ⟨e,hf.continuous.subtype_mk (fun y => (e y).property),hinv⟩
  refine ⟨k,⟨fun _ => rfl,?_⟩,hf,hi⟩
  intro b
  refine ⟨curve hx m b,rfl,Iso.refl o _,fun y => ?_⟩
  exact congrArg Prod.snd (toPullback_fiber o hx m b y)

end ComplexFiberBundle.Geometry.HodgeVariation.SurfaceMarking.MarkedClassification
end
