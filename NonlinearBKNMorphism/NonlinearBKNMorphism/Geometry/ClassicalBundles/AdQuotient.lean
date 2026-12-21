import NonlinearBKNMorphism.Geometry.ClassicalBundles.AdAtlas

/-!
# The smooth projection to the adjoint bundle

The projection out of the orbit trivialization P × 𝔤 is smooth and
surjective. Its fibers are exactly the orbits for the diagonal right action.
-/

noncomputable section

open Filter Set
open scoped Topology Manifold ContDiff
open NonlinearHodge.PaperGeometry NonlinearHodge.PaperGeometry.AssociatedHiggs
open NzLean.DifferentialGeometry.Lemma232 NzLean.ComplexGeometry.AssociatedBundle


namespace NonlinearBKNMorphism.ClassicalBundles.Principal

universe u

variable {G S : ComplexManifold.{u}} [Group G.carrier]
  {P E : Type u} [NormedSpace ℝ S.model] [IsScalarTower ℝ ℂ S.model]
  [rG : NormedSpace ℝ G.model] [IsScalarTower ℝ ℂ G.model]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace P] [ChartedSpace E P]
  (D : NzLean.ComplexGeometry.AssociatedBundle.Principal S G P E)

open NonlinearBKNMorphism.Subfibrations
open NonlinearBKNMorphism.Subfibrations.Associated

local notation "B" => 𝓘(ℝ,S.model)
local notation "J" => 𝓘(ℝ,E)
local notation "K" => 𝓘(ℝ,G.model)
local notation "L" => ModelWithCorners.prod B K
local notation "C" => 𝓘(ℂ,G.model)

open Bundle ComplexFiberBundle.Geometry.HarmonicMetrics
open NonlinearBKNMorphism.Dolbeault

attribute [local instance] baseReal

def classMap (q : P × G.model) : (adAtlas D).Total :=
  (adAtlas D).point (D.proj q.1)
    (adCoordinates D (D.proj q.1) (adClass D ⟨q.1,rfl⟩ q.2))

theorem classMap_at {s : S.carrier} (p : FiberPoint D s) (a : G.model) :
    classMap D (p.val,a) = (adAtlas D).point s (adCoordinates D s (adClass D p a)) := by
  rcases p with ⟨p,rfl⟩
  rfl

theorem classMap_surjective : Function.Surjective (classMap D) := by
  rintro ⟨s,v⟩
  let p := based D s (D.charts s).some
  refine ⟨(p.val,v),?_⟩
  exact (classMap_at D p v).trans (congrArg ((adAtlas D).point s) (adClass_at D p v))

private theorem eq_at {s : S.carrier} (p q : FiberPoint D s) (a b : G.model)
    (h : classMap D (p.val,a) = classMap D (q.val,b)) :
    ∃ g : G.carrier, D.right p.val g = q.val ∧ localAd G g⁻¹ a = b := by
  rw [classMap_at D p,classMap_at D q] at h
  have e := (adCoordinates D s).injective
    (show adCoordinates D s (adClass D p a) = adCoordinates D s (adClass D q b)
      from congrArg (fun x : (adAtlas D).Total => (show G.model from x.2)) h)
  obtain ⟨g,hg,hb⟩ := (adClass_eq_iff D p q a b).mp e
  exact ⟨g,congrArg Subtype.val hg,hb⟩

theorem classMap_eq_iff (p q : P) (a b : G.model) :
    classMap D (p,a) = classMap D (q,b) ↔
      ∃ g : G.carrier, D.right p g = q ∧ localAd G g⁻¹ a = b := by
  constructor
  · intro h
    have e : D.proj p = D.proj q := congrArg (adAtlas D).proj h
    exact eq_at D (s := D.proj q) ⟨p,e⟩ ⟨q,rfl⟩ a b h
  · rintro ⟨g,rfl,rfl⟩
    let x : FiberPoint D (D.proj p) := ⟨p,rfl⟩
    exact (classMap_at D x a).trans
      ((congrArg (fun u => (adAtlas D).point (D.proj p) (adCoordinates D _ u))
        (adClass_move D x a g).symm).trans (classMap_at D (move D x g) _).symm)

theorem classMap_frame (i : AllFrames D) (q : P × G.model) (hi : D.proj q.1 ∈ i.2.dom) :
    (adAtlas D).frame i (D.proj q.1) (classMap D q).2 = localAd G (i.2.coord q.1) q.2 := by
  let _ := principalLieGroup D
  let p : FiberPoint D (D.proj q.1) := ⟨q.1,rfl⟩
  let g := i.2.coord q.1
  let t := atFrame D i (D.proj q.1) hi
  have e : move D t g = p := Subtype.ext (i.2.recover q.1 hi)
  refine (frame_adCoordinates D i _ hi (adClass D p q.2)).trans ?_
  change (adClass D p q.2).val t = localAd G g q.2
  have h := (adClass D p q.2).property t g
  rw [e,adClass_at] at h
  exact (congrArg (localAd G g) h).trans (by
    rw [← ContinuousLinearMap.comp_apply,← localAd_mul,mul_inv_cancel,
      localAd_eq_adjointD,adjointD_one]
    rfl) |>.symm

set_option maxHeartbeats 1200000 in
theorem classMap_smooth : ContMDiff (ModelWithCorners.prod J K) 𝓘(ℝ,S.model × G.model) ∞ (classMap D) := by
  have hr : NormedSpace.restrictScalars ℝ ℂ G.model = rG := by
    apply NormedSpace.ext
    funext t y
    exact IsScalarTower.algebraMap_smul ℂ t y
  subst rG
  rw [modelWithCornersSelf_prod]
  intro q
  let i : AllFrames D := ⟨D.proj q.1,(D.charts (D.proj q.1)).some⟩
  have hq : D.proj q.1 ∈ i.2.dom := i.2.mem
  let e := (adAtlas D).realBundle.localTriv i
  let _ : MemTrivializationAtlas e := ⟨⟨i,rfl⟩⟩
  apply (e.contMDiffAt_iff (IB := B) (show classMap D q ∈ e.source from hq)).mpr
  have hp : ContMDiff (ModelWithCorners.prod J K) B ∞ (fun z : P × G.model => D.proj z.1) :=
    D.smoothProj.comp contMDiff_fst
  refine ⟨hp q,?_⟩
  have hn : D.proj ⁻¹' i.2.dom ∈ 𝓝 q.1 :=
    (D.smoothProj q.1).continuousAt.preimage_mem_nhds (i.2.open_dom.mem_nhds hq)
  let M := ContinuousLinearMap.restrictScalarsL ℂ G.model G.model ℝ ℝ
  have h₁ : ContMDiffAt (ModelWithCorners.prod J K) J ∞ Prod.fst q := contMDiff_fst q
  have h₂ : ContMDiffAt (ModelWithCorners.prod J K) K ∞ Prod.snd q := contMDiff_snd q
  have h := ((contMDiff_iff_contDiff.mpr (M.contDiff (n := ∞))).comp
    (localAd_smooth D)).contMDiffAt.comp q
      ((i.2.smooth_coord.contMDiffAt hn).comp q h₁)
  refine (h.clm_apply h₂).congr_of_eventuallyEq ?_
  filter_upwards [(hp q).continuousAt.eventually (i.2.open_dom.eventually_mem hq)] with r hr
  exact classMap_frame D i r hr

end NonlinearBKNMorphism.ClassicalBundles.Principal
