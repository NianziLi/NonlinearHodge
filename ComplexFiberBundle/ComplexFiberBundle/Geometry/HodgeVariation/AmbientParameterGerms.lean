import ComplexFiberBundle.Geometry.HodgeVariation.SmoothGaugeBox

noncomputable section
open Set Filter
open scoped Topology ContDiff
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.ProductChart
open BundleTypes

set_option maxHeartbeats 2400000

variable {T : Parameter} {S : Type*}

/-- Use the given parameter point outside the coordinate domain. Only
the germ at an interior point of the domain will be used. -/
def ret (t₀ : T.Pts) (b : Coord T.dim) : T.Pts := by
  classical
  exact if h : b ∈ T.region then ⟨b,h⟩ else t₀

theorem val_ret (t₀ : T.Pts) {b : Coord T.dim} (hb : b ∈ T.region) :
    (ret t₀ b).val = b := by
  simp only [ret,dite_eq_left hb]

theorem ret_val (t₀ t : T.Pts) : ret t₀ t.val = t :=
  Subtype.ext (val_ret t₀ t.property)

theorem ret_cont (hT : IsOpen T.region) (t₀ : T.Pts) {b : Coord T.dim} (hb : b ∈ T.region) :
    ContinuousAt (ret t₀) b := by
  apply Topology.IsInducing.subtypeVal.continuousAt_iff.mpr
  apply continuousAt_id.congr
  filter_upwards [hT.eventually_mem hb] with y hy
  exact (val_ret t₀ hy).symm

def ambientSet (T : Parameter) (U : Set (S × T.Pts)) : Set (S × Coord T.dim) :=
  (fun q : S × T.Pts => (q.1,q.2.val)) '' U

theorem ambient_mem (t₀ : T.Pts) {U : Set (S × T.Pts)} {p : S × Coord T.dim} :
    p ∈ ambientSet T U ↔ p.2 ∈ T.region ∧ (p.1,ret t₀ p.2) ∈ U := by
  constructor
  · rintro ⟨⟨s,t⟩,hu,rfl⟩
    exact ⟨t.property,by simpa only [ret_val] using hu⟩
  · rintro ⟨hp,hu⟩
    exact ⟨(p.1,ret t₀ p.2),hu,Prod.ext rfl (val_ret t₀ hp)⟩

variable [TopologicalSpace S]

theorem ambient_open (hT : IsOpen T.region) {U : Set (S × T.Pts)} (hU : IsOpen U) :
    IsOpen (ambientSet T U) := by
  have h : IsOpenMap (id : S → S) := fun V hV => by simpa only [Set.image_id] using hV
  exact (h.prodMap hT.isOpenEmbedding_subtypeVal.isOpenMap) U hU

variable {G Z κ η : Type*} [TopologicalSpace G] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {D : Charts S (Fin 2 → ℝ) κ} {H : Charts G Z η}

/-- On an open parameter domain a smooth representative of the relative
germ is a smooth representative of the ambient germ as well. -/
theorem joint_ambient (hT : IsOpen T.region) (t₀ : T.Pts)
    {u : S × T.Pts → G} {p : S × Coord T.dim}
    (hp : p.2 ∈ T.region)
    (hu : JointAt D H (fun t : T.Pts => t.val) u (p.1,ret t₀ p.2)) :
    JointAt D H id (fun q => u (q.1,ret t₀ q.2)) p := by
  let r := fun q : S × Coord T.dim => (q.1,ret t₀ q.2)
  have hr : ContinuousAt r p :=
    continuousAt_fst.prodMk ((ret_cont hT t₀ hp).comp continuousAt_snd)
  refine ⟨hu.1.comp (f := r) hr,?_⟩
  intro i j hi hj
  obtain ⟨v,hv,he⟩ := hu.2 i j hi hj
  change ContDiffAt ℝ ∞ v (D.c i p.1,(ret t₀ p.2).val) at hv
  rw [val_ret t₀ hp] at hv
  refine ⟨v,hv,?_⟩
  filter_upwards [hr.eventually he,
    (continuousAt_snd (p := p)).eventually (hT.eventually_mem hp)] with q hq hq'
  change H.c j (u (q.1,ret t₀ q.2)) = v (D.c i q.1,(ret t₀ q.2).val) at hq
  rw [val_ret t₀ hq'] at hq
  exact hq

/-- A fixed smooth gauge defines a jointly smooth gauge on any product
with a real normed parameter space. -/
theorem joint_constant {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {u : S → G} {p : S × B} (hu : SmoothGroupAt D H u p.1) :
    JointAt D H id (fun y : S × B => u y.1) p := by
  refine ⟨hu.1.comp (f := Prod.fst) continuousAt_fst,?_⟩
  intro i j hi hj
  let v := (H.c j) ∘ u ∘ (D.c i).symm
  have hv : ContDiffAt ℝ ∞ v (D.c i p.1) := hu.2 i j hi hj
  refine ⟨v ∘ Prod.fst,hv.comp (f := Prod.fst) (D.c i p.1,p.2) contDiffAt_fst,?_⟩
  filter_upwards [(continuousAt_fst (p := p)).eventually
    ((D.c i).open_source.eventually_mem hi)] with q hq
  simp only [Function.comp_apply,v,(D.c i).left_inv hq]

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.ProductChart
end
