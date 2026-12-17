import ComplexFiberBundle.Geometry.HodgeVariation.IdentifiedClassifyingFamily
import ComplexFiberBundle.Geometry.HodgeVariation.PrincipalHiggsComparison
import ComplexFiberBundle.Geometry.HodgeVariation.CanonicalFrameFunctions

noncomputable section
open Set Filter
open scoped Topology ContDiff
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.ProductChart
open BundleTypes Marked

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {S G E Z κ η ι : Type*} [TopologicalSpace S] [Group G] [TopologicalSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {T : Parameter} {D : Charts S (Fin 2 → ℝ) κ} {H : Charts G Z η} {e : η}
    {V : T.Pts → Type*} [∀ t, TopologicalSpace (V t)] {t₀ : T.Pts}
    {A : ∀ t, Atlas (V t) E S G ι}

variable {α F : Type*} {c : T.Pts → α → OpenPartialHomeomorph S ℂ}
    {fr : Marked.Frames T V α Z} {u : T.Pts → FixedTensor ι E Z}
    [NormedAddCommGroup F] [NormedSpace ℂ F]

variable (hc : Marking T D c) (hol : CurveHol T c)
    (L : α → Curve (Coord T.dim) D) (hl : Realizes (T := T) L c)

def centralCurve (t : T.Pts) (hc : Marking T D c) (hol : CurveHol T c) :
    CurveAtlas S α where
  e := c t
  cover := hc.cover t
  compatible i k x hi hk := by
    have hd : DifferentiableAt ℂ (fun z : ℂ => (t.val,z)) (c t i x) :=
      (differentiableAt_const _).prodMk differentiableAt_id
    have he := (hol t t i k x hi hk).comp (f := fun z : ℂ => (t.val,z)) (c t i x) hd
    simpa only [Function.comp_def,curveTransition,ret_val] using he

include hl in
theorem central_smooth (t : T.Pts) (i : α) (k : κ) (x : S)
    (hi : x ∈ (c t i).source) (hk : x ∈ (D.c k).source) :
    ContDiffAt ℝ ∞ (D.c k ∘ (c t i).symm) (c t i x) := by
  let C := (L i).c
  have hq : (t.val,x) ∈ C.source := (hl i t x hi).1
  have eq : C (t.val,x) = (t.val,c t i x) := (hl i t x hi).2
  have hp : (t.val,c t i x) ∈ C.target := eq ▸ C.map_source hq
  have hs : C.symm (t.val,c t i x) = (t.val,x) := by rw [← eq,C.left_inv hq]
  have hd := ((L i).inverse _ hp).2 k (by change (C.symm _).2 ∈ _;rwa [hs])
  have hg : ContDiffAt ℝ ∞ (fun z : ℂ => (t.val,z)) (c t i x) :=
    contDiffAt_const.prodMk contDiffAt_id
  apply (hd.comp (f := fun z : ℂ => (t.val,z)) (c t i x) hg).congr_of_eventuallyEq
  filter_upwards [(c t i).open_target.eventually_mem ((c t i).map_source hi)] with z hz
  obtain ⟨hm,he⟩ := hl i t _ ((c t i).map_target hz)
  rw [(c t i).right_inv hz] at he
  change D.c k ((c t i).symm z) = D.c k (((L i).c.symm (t.val,z)).2)
  rw [← he,(L i).c.left_inv hm]

include hl in
theorem frame_refinement {r : ∀ t, Subtype (stablePair (A t) (c t) H e F)}
    (hf : Marked.familyIn (D := T) (X := fun _ => S) A c H (fun t => (r t).val) fr)
    (t : T.Pts) :
    ∃ l : CurveAtlas S (α × ℂ), Refines (centralCurve t hc hol) l Prod.fst ∧
      FramedAtlas.CurveCompatible l D ∧ Nonempty (FramedAtlas (A t) l H (r t).val) := by
  let k : T.Pts → T.Pts := fun _ => t
  have hk : ParamHol T T k :=
    ⟨continuous_const,fun _ => ⟨fun _ => t.val,
      Eventually.of_forall (fun _ => differentiableAt_const _),
      Eventually.of_forall (fun _ => rfl)⟩⟩
  have he := familyIn_precomp (D := T) (X := fun _ => S)
    A c H (fun t => (r t).val) fr hf k hk
  obtain ⟨l,R,hf'⟩ := frames_refinement (j := centralCurve t hc hol)
    (r := fun _ : T.Pts => r t) (f := fr.precomp k) he t
  refine ⟨l,R,?_,hf'⟩
  intro i a x hi ha
  have hm : x ∈ (c t i.1).source := R.source i hi
  rw [R.eq i,R.inv i]
  exact ⟨hc.smooth t i.1 a x hm ha,central_smooth L hl t i.1 a x hm ha⟩

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.ProductChart
end
