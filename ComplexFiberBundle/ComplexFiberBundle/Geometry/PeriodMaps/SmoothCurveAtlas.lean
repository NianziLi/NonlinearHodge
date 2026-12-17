import ComplexFiberBundle.Geometry.PeriodMaps.CurveIntegralHomologyFiniteFree
import ComplexFiberBundle.Geometry.HodgeVariation.RadialCurveTrivialization
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Geometry.Manifold.MFDeriv.Basic
namespace ComplexFiberBundle.Geometry.PeriodMaps.FlatPeriods

noncomputable section
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open ComplexFiberBundle.Geometry.PeriodMaps.SingularPath
open scoped Manifold ContDiff Topology unitInterval
open Filter
universe u v w
variable {X : Type u} {S : Type v} [TopologicalSpace X] [TopologicalSpace S]

variable {f : X → S} {s : S} {d n : ℕ}
namespace FiberChart
variable (P : Presentation f s d n)

theorem jc : Continuous (fun x : CurveFiber f s => P.j x.val) := by
  apply P.continuous_j.comp_continuous continuous_subtype_val
  intro x
  change f x.val ∈ P.e.source
  rw [x.property]
  exact P.mem

theorem image (x : CurveFiber f s) : (P.e s, P.j x.val) ∈ locus f P.e P.j :=
  ⟨x.val,by rw [x.property]; exact P.mem,congrArg P.e x.property,rfl⟩

theorem recovered (x : CurveFiber f s) : P.decode (P.e s,P.j x.val) = x.val := by
  have he := P.recover x.val (by rw [x.property]; exact P.mem)
  rw [x.property] at he
  exact he

theorem decoded {v : Mat n} (hv : (P.e s,v) ∈ locus f P.e P.j) :
    f (P.decode (P.e s,v)) = s ∧ P.j (P.decode (P.e s,v)) = v := by
  obtain ⟨x,hx,he,hj⟩ := hv
  change P.e (f x) = P.e s at he
  change P.j x = v at hj
  have hx' := congrArg P.e.symm he
  rw [P.e.left_inv hx,P.e.left_inv P.mem] at hx'
  rw [← he, ← hj, P.recover x hx]
  exact ⟨hx', rfl⟩

include P in
theorem hausdorff : T2Space (CurveFiber f s) := by
  rw [t2_iff_isClosed_diagonal]
  have h : Set.diagonal (CurveFiber f s) =
      {p : CurveFiber f s × CurveFiber f s | P.j p.1.val = P.j p.2.val} := by
    ext p
    change p.1 = p.2 ↔ P.j p.1.val = P.j p.2.val
    constructor
    · intro h
      rw [h]
    · intro h
      apply Subtype.ext
      exact (recovered P p.1).symm.trans
        ((congrArg (fun v => P.decode (P.e s,v)) h).trans (recovered P p.2))
  rw [h]
  exact isClosed_eq ((jc P).comp continuous_fst) ((jc P).comp continuous_snd)

include P in
theorem compact : CompactSpace (CurveFiber f s) := by
  let K : Set (Mat n) := {v | (P.e s,v) ∈ locus f P.e P.j}
  have hK : IsClosed K := by
    have he : K = (fun v : Mat n => (P.e s,v)) ⁻¹'
        {q : Base d × Mat n | q.1 ∈ P.e.target → q ∈ locus f P.e P.j} := by
      ext v
      exact ⟨fun h _ => h,fun h => h (P.e.map_source P.mem)⟩
    rw [he]
    exact P.closed.preimage (continuous_const.prodMk continuous_id)
  have hc : IsCompact K := by
    apply (isCompact_sphere (0 : Mat n) 1).of_isClosed_subset hK
    intro v hv
    have h := decoded P hv
    rw [Metric.mem_sphere, dist_zero_right, ← h.2]
    exact (P.projective _ (by rw [h.1]; exact P.mem)).1
  have hEq : {x | f x = s} = (fun v => P.decode (P.e s,v)) '' K := by
    ext x
    constructor
    · intro hx
      exact ⟨P.j x,image P ⟨x,hx⟩,recovered P ⟨x,hx⟩⟩
    · rintro ⟨v,hv,rfl⟩
      exact (decoded P hv).1
  refine (isCompact_iff_compactSpace (s := {x | f x = s})).mp ?_
  rw [hEq]
  exact hc.image_of_continuousOn (P.continuous_decode.comp
    (continuous_const.prodMk continuous_id).continuousOn (fun _ h => h))

abbrev LocalSlice := Slice (locus f P.e P.j)
variable (a : LocalSlice P)
def target : Set ℂ := {z | realCoordinates (P.e s,z) ∈ a.U}
def source : Set (CurveFiber f s) := {x | a.Rep (P.e s) (P.j x.val)}

theorem inImage (z : ℂ) (hz : z ∈ target P a) :
    (P.e s,a.g (realCoordinates (P.e s,z))) ∈ locus f P.e P.j :=
  a.lands (realCoordinates (P.e s,z)) hz

def back (x₀ : CurveFiber f s) (z : ℂ) : CurveFiber f s := by
  classical
  exact if hz : z ∈ target P a then
    ⟨P.point a (P.e s,z), (decoded P (inImage P a z hz)).1⟩ else x₀

theorem back_val (x₀ : CurveFiber f s) {z : ℂ} (hz : z ∈ target P a) :
    (back P a x₀ z).val = P.point a (P.e s,z) := by
  simp [back,hz]

theorem back_j (x₀ : CurveFiber f s) {z : ℂ} (hz : z ∈ target P a) :
    P.j (back P a x₀ z).val = a.g (realCoordinates (P.e s,z)) := by
  rw [back_val P a x₀ hz]
  exact (decoded P (inImage P a z hz)).2

def front (x : CurveFiber f s) : ℂ :=
  Complex.mk (a.k (P.j x.val)).1 (a.k (P.j x.val)).2

theorem toTarget {x : CurveFiber f s} (hx : x ∈ source P a) :
    front P a x ∈ target P a := hx.1

theorem coord_cont : Continuous (fun z : ℂ => realCoordinates (P.e s,z)) :=
  continuous_const.prodMk (Complex.continuous_re.prodMk Complex.continuous_im)

theorem front_cont : ContinuousOn (front P a) (source P a) := by
  intro x hx
  have hc := (a.ck (P.e s, a.k (P.j x.val)) hx.1).continuousAt
  rw [hx.2] at hc
  have h := hc.comp (f := fun x : CurveFiber f s => P.j x.val) (x := x) (jc P).continuousAt
  exact (Complex.equivRealProdCLM.symm.continuous.continuousAt.comp h).continuousWithinAt

theorem back_cont (x₀ : CurveFiber f s) : ContinuousOn (back P a x₀) (target P a) := by
  have hg : ContinuousOn (fun z : ℂ => a.g (realCoordinates (P.e s,z))) (target P a) :=
    a.cg.continuousOn.comp (coord_cont P).continuousOn (fun _ h => h)
  have hd := P.continuous_decode.comp (continuousOn_const.prodMk hg)
    (show Set.MapsTo _ _ _ from fun z hz => inImage P a z hz)
  have he : ContinuousOn (fun z => (back P a x₀ z).val) (target P a) :=
    hd.congr fun _ h => back_val P a x₀ h
  rw [continuousOn_iff_continuous_domRestrict] at he ⊢
  exact he.subtype_mk _

theorem openSource : IsOpen (source P a) := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  have h := a.around (P.e s, a.k (P.j x.val)) hx.1
  rw [hx.2] at h
  have hc : Continuous (fun y : CurveFiber f s => (P.e s, P.j y.val)) :=
    continuous_const.prodMk (jc P)
  filter_upwards [hc.continuousAt.eventually h] with y hy
  exact hy (image P y)

def chart (x₀ : CurveFiber f s) : OpenPartialHomeomorph (CurveFiber f s) ℂ where
  toFun := front P a
  invFun := back P a x₀
  source := source P a
  target := target P a
  map_source' := fun _ hx => toTarget P a hx
  map_target' := by
    intro z hz
    change a.Rep (P.e s) (P.j (back P a x₀ z).val)
    rw [back_j P a x₀ hz]
    unfold Slice.Rep
    rw [a.left _ hz]
    exact ⟨hz,rfl⟩
  left_inv' := by
    intro x hx
    apply Subtype.ext
    rw [back_val P a x₀ (toTarget P a hx)]
    change P.decode (P.e s,a.g (P.e s,a.k (P.j x.val))) = x.val
    rw [hx.2,recovered]
  right_inv' := by
    intro z hz
    unfold front
    rw [back_j P a x₀ hz,a.left _ hz]
    rfl
  open_source := openSource P a
  open_target := a.op.preimage (coord_cont P)
  continuousOn_toFun := front_cont P a
  continuousOn_invFun := back_cont P a x₀

theorem transition (h : P.Compatible P) (b : LocalSlice P)
    (ha : a ∈ P.charts) (hb : b ∈ P.charts) (x y : CurveFiber f s) :
    let T := (chart P a x).symm.trans (chart P b y)
    ContDiffOn ℂ ∞ T T.source := by
  let T := (chart P a x).symm.trans (chart P b y)
  have hd : DifferentiableOn ℂ T T.source := by
    apply DifferentiableOn.congr _ (show Set.EqOn T
      (fun z => (P.coordinates b (P.point a (P.e s,z))).2) T.source from ?_)
    · have hv := h.2 a ha b hb
      refine (hv.comp (show DifferentiableOn ℂ (fun z : ℂ => (P.e s,z)) T.source from by fun_prop) ?_).snd
      intro z hz
      have ha' : z ∈ target P a := hz.1
      have hb' : (back P a x z) ∈ source P b := hz.2
      have he := back_val P a x ha'
      change realCoordinates (P.e s,z) ∈ a.U ∧ f (P.point a (P.e s,z)) ∈ P.e.source ∧
        b.Rep (P.e (f (P.point a (P.e s,z)))) (P.j (P.point a (P.e s,z)))
      rw [← he,(back P a x z).property]
      exact ⟨ha', P.mem,hb'⟩
    · intro z hz
      change front P b (back P a x z) = _
      unfold front
      rw [back_val P a x hz.1]
      rfl
  exact (hd.analyticOnNhd T.open_source).contDiffOn T.open_source.uniqueDiffOn

theorem manifold (h : P.Compatible P) :
    ∃ C : ChartedSpace ℂ (CurveFiber f s), let _ := C; IsManifold 𝓘(ℂ, ℂ) ∞ (CurveFiber f s) := by
  classical
  choose l hl hx using fun x : CurveFiber f s => P.cover _ _ (image P x)
  let C : ChartedSpace ℂ (CurveFiber f s) :=
    ⟨Set.range (fun x => chart P (l x) x), fun x => chart P (l x) x,
      hx,fun x => ⟨x,rfl⟩⟩
  refine ⟨C, ?_⟩
  let _ := C
  let _ : HasGroupoid (CurveFiber f s) (contDiffGroupoid ∞ 𝓘(ℂ, ℂ)) := by
    constructor
    rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
    exact ⟨(transition P (l x) h (l y) (hl x) (hl y) x y).mono Set.inter_subset_left,
      (transition P (l y) h (l x) (hl y) (hl x) y x).mono Set.inter_subset_left⟩
  exact IsManifold.mk
end FiberChart

end

end ComplexFiberBundle.Geometry.PeriodMaps.FlatPeriods
