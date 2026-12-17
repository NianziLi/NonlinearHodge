import ComplexFiberBundle.Geometry.HodgeVariation.GaugeBoxSections
import ComplexFiberBundle.Geometry.HodgeVariation.AmbientParameterGerms
import ComplexFiberBundle.Geometry.HodgeVariation.GaugeBoxHomeomorph
import ComplexFiberBundle.Geometry.HodgeVariation.GaugeCoordinatesSmooth

noncomputable section
open Set Filter
open scoped Topology ContDiff
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.ProductChart
open BundleTypes
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {S G E Z κ η ι : Type*} [TopologicalSpace S] [Group G] [TopologicalSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {T : Parameter} {D : Charts S (Fin 2 → ℝ) κ} {H : Charts G Z η} {e : η}
    {V : T.Pts → Type*} [∀ t, TopologicalSpace (V t)] {t₀ : T.Pts}
    {A : ∀ t, Atlas (V t) E S G ι}

/-- A smooth product identification and the actual family sections
appearing in its expression. Each section comes with a marked curve chart. -/
structure Framed (T : Parameter) {V : T.Pts → Type*} [∀ t, TopologicalSpace (V t)]
    (A : ∀ t, Atlas (V t) E S G ι) (D : Charts S (Fin 2 → ℝ) κ)
    (H : Charts G Z η) (t₀ : T.Pts) where
  parameter : IsOpen T.region
  pr : ∀ t, Principal (A t) D H
  F : Family (fun t => ofPrincipal (pr t)) t₀
  σ : S → ∀ p : S × T.Pts, V p.2
  sections : ∀ i p, p ∈ F.U i → (A p.2).π (σ i p) = p.1 ∧
    F.frame i p = (patch (pr p.2) p.1).ρ (σ i p)
  R : ProductGauge (fun t : T.Pts => t.val) pr F σ
  L : S → Curve (Coord T.dim) D
  source : ∀ i p, p ∈ F.U i → (p.2.val,p.1) ∈ (L i).c.source

namespace Framed

variable (Y : Framed T A D H t₀)

def U : Set (Coord T.dim) := Subtype.val '' Y.R.N

theorem open_U : IsOpen Y.U := Y.parameter.isOpenMap_subtype_val _ Y.R.op

theorem center_mem : t₀.val ∈ Y.U := ⟨t₀,Y.R.mem,rfl⟩

def W (r i : S) : Set (S × T.Pts) :=
  {p | p.2 ∈ Y.R.N ∧ p ∈ Y.F.U i ∧ (p.1,t₀) ∈ Y.F.U i ∧ p.1 ∈ (patch (Y.pr t₀) r).V}

theorem open_W (r i : S) : IsOpen (Y.W r i) :=
  (Y.R.op.preimage continuous_snd).inter ((Y.F.op i).inter
    (((Y.F.op i).preimage (show Continuous (fun p : S × T.Pts => (p.1,t₀)) by fun_prop)).inter
      ((patch (Y.pr t₀) r).op.preimage continuous_fst)))

def matrix (r i : S) (p : S × Coord T.dim) :=
  Y.R.c i (p.1,ret t₀ p.2) * (referenceGauge Y.pr Y.σ t₀ r i p.1)⁻¹

variable [IsTopologicalGroup G] [FiniteDimensional ℂ Z]

theorem smooth_matrix (hg : ComplexSemisimple H e) (r i : S) (p : S × Coord T.dim)
    (hp : p ∈ ambientSet T (Y.W r i)) :
    JointAt D H id (Y.matrix r i) p := by
  obtain ⟨ht,hn,hi,h₀,hr⟩ := (ambient_mem t₀).1 hp
  have a := (Y.R.coefficients i (p.1,ret t₀ p.2) hn hi h₀).1
  have b := reference_smooth hg Y.pr Y.F Y.σ Y.sections r i p.1 hr h₀
  exact JointAt.mul hg (joint_ambient Y.parameter t₀ ht a)
    (JointAt.inv hg (joint_constant b))

/-- The output group coordinate equals the actual frame component of
the image of a point of the reference bundle, even though auxiliary
real principal charts may vary from one patch to the next. -/
def box (hg : ComplexSemisimple H e) (r i : S) (l : ι) (k : η) :
    Box (Coord T.dim) (A t₀) D H r where
  C := patch (Y.pr t₀) r
  L := Y.L i
  i := l
  j := k
  W := ambientSet T (Y.W r i)
  op := ambient_open Y.parameter (Y.open_W r i)
  M := Y.matrix r i
  smooth := Y.smooth_matrix hg r i

theorem cover (hg : ComplexSemisimple H e) (l : ι) (q : Coord T.dim × E)
    (hq : q ∈ Y.U ×ˢ ((A t₀).c l).target) :
    ∃ r i k, q ∈ (Y.box hg r i l k).domain := by
  rcases q with ⟨b,y⟩
  obtain ⟨⟨t,ht,rfl⟩,hy⟩ := hq
  let p := ((A t₀).c l).symm y
  let x := (A t₀).π p
  obtain ⟨i,hi,h₀⟩ := Y.R.cover x t ht
  let C := patch (Y.pr t₀) x
  obtain ⟨k,hk⟩ := H.cover (Y.matrix x i (x,t.val) * C.ρ p)
  exact ⟨x,i,k,hy,C.mem,Y.source i (x,t) hi,⟨(x,t),⟨ht,hi,h₀,C.mem⟩,rfl⟩,hk⟩

theorem actual (hg : ComplexSemisimple H e) (r i : S) (l : ι) (k : η)
    (q : Coord T.dim × E) (hq : q ∈ (Y.box hg r i l k).domain) :
    let p := ((A t₀).c l).symm q.2
    let x := (A t₀).π p
    let z := (Y.box hg r i l k).toCoord q
    q ∈ Y.U ×ˢ ((A t₀).c l).target ∧ z.1 = q.1 ∧ z.2.1 = ((Y.L i).c (q.1,x)).2 ∧
    ∃ t : T.Pts, ∃ ht : t ∈ Y.R.N, t.val = q.1 ∧ (x,t) ∈ Y.F.U i ∧
      Y.R.f t ht p = (A t).R ((H.c k).symm z.2.2) (Y.σ i (x,t)) := by
  intro p x z
  obtain ⟨hy,_,_,hw,hk⟩ := hq
  change (x,q.1) ∈ ambientSet T (Y.W r i) at hw
  obtain ⟨hb,hn,hi,h₀,hr⟩ := (ambient_mem t₀).1 hw
  have he : (H.c k).symm z.2.2 = Y.matrix r i (x,q.1) * (patch (Y.pr t₀) r).ρ p :=
    (H.c k).left_inv hk
  refine ⟨⟨⟨ret t₀ q.1,hn,val_ret t₀ hb⟩,hy⟩,rfl,rfl,ret t₀ q.1,hn,val_ret t₀ hb,hi,?_⟩
  rw [he]
  exact change_frame Y.pr Y.F Y.σ Y.sections Y.R r i (ret t₀ q.1) hn p hr hi h₀

end Framed

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.ProductChart
end
