import ComplexFiberBundle.Geometry.HodgeVariation.FieldCoordinateTransport

noncomputable section
open Set Filter
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect
open TensorJet FramedJet BundleTypes

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {P E S G ι κ η Z : Type*}
    [TopologicalSpace P] [TopologicalSpace S] [Group G] [TopologicalSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {A : Atlas P E S G ι}
    {H : Charts G Z η} {e : η} {u : FixedTensor ι E Z}
    {κ₀ : Type*} {D : Charts S (Fin 2 → ℝ) κ₀}
    {j : CurveAtlas S κ} [IsTopologicalGroup G]

namespace Marked.FramedAtlas
variable (U : FramedAtlas A j H u) (pr : Principal A D H)
    (h : FrameAtlas.Compatible A (U.chartFamily pr))

variable (hc : ComplexSemisimple H e)

/-- A product chart centered in the group direction at the given point. -/
def centered (e : η) (i : κ) (p : P) := (i,e,U.ratio pr i p)

include hc in
theorem centered_mem (i : κ) (p : P) (hi : A.π p ∈ (j.e i).source) :
    p ∈ ((U.frameAtlas pr h).c (U.centered pr e i p)).source := by
  change A.π p ∈ (j.e i).source ∧
    U.ratio pr i p * (U.ratio pr i p)⁻¹ ∈ (H.c e).source
  rw [mul_inv_cancel]
  exact ⟨hi,hc.identityChart⟩

theorem centered_coord (e : η) (i : κ) (p : P) :
    (U.frameAtlas pr h).c (U.centered pr e i p) p = axis H e (j.e i (A.π p)) := by
  change (j.e i (A.π p),H.c e (U.ratio pr i p * (U.ratio pr i p)⁻¹)) = _
  rw [mul_inv_cancel]
  rfl

include hc in
/-- Differential of the actual product transition, split into its
base and vertical directions. -/
theorem switch_differential (i k : κ) (x : S) (hi : x ∈ (j.e i).source)
    (hk : x ∈ (j.e k).source) (a : ℂ) (b : Z) :
    let g := U.ratio pr i (U.sectionAt k x)
    fderiv ℝ (switchChart (U.frameAtlas pr h) (i,e,1) (k,e,1) g)
      (axis H e (j.e k x)) (a,b) =
      (j.jac k i x * a,adjointAt H e g b + (j.jac k i x * a) • U.principalDelta pr e i k x) := by
  intro g
  let B := U.frameAtlas pr h
  let q := axis H e (j.e k x)
  let f := switchChart B (i,e,1) (k,e,1) g
  let y := H.c e 1
  let w := fun z => j.e i ((j.e k).symm z)
  let t := fun z => U.ratio pr i (U.sectionAt k ((j.e i).symm z))
  have hw : w (j.e k x) = j.e i x := by simp only [w,(j.e k).left_inv hk]
  have hy : (H.c e).symm y = 1 := (H.c e).left_inv hc.identityChart
  have ht : t (j.e i x) = g := by simp only [t,g,(j.e i).left_inv hi]
  have hm := U.recenter pr h hc i k x hi hk
  have he := U.recenter_germ pr h (e := e) i k x hi hk g
  have hq : q ∈ (B.c (B.tr (k,e,1) g⁻¹)).target :=
    ⟨(j.e k).map_source hk,(H.c e).map_source hc.identityChart⟩
  have hf : DifferentiableAt ℝ f q := (B.change _ _ q hq hm).differentiableAt (by simp)
  have hbase : fderiv ℝ f q (a,0) =
      (j.jac k i x * a,(j.jac k i x * a) • U.principalDelta pr e i k x) := by
    have dz : HasDerivAt w (j.jac k i x) (j.e k x) := (j.compatible k i x hk hi).hasDerivAt
    have hu := (U.ratio_hol pr i k x hi hk).mul (GroupAt.const H g⁻¹ _) hc
    have hd : HasDerivAt (fun z => H.c e (t z * g⁻¹)) (U.principalDelta pr e i k x)
        (j.e i x) := by
      apply DifferentiableAt.hasDerivAt
      apply hu.2 e
      change t (j.e i x) * g⁻¹ ∈ _
      rw [ht,mul_inv_cancel]
      exact hc.identityChart
    rw [← hw] at hd
    let r := fun z : ℂ => (z,y)
    have da := (hasFDerivAt_id (𝕜 := ℝ) (j.e k x)).prodMk (hasFDerivAt_const y (j.e k x))
    have dd := (dz.prodMk (hd.scomp (j.e k x) dz)).hasFDerivAt.restrictScalars ℝ
    have hs : f ∘ r =ᶠ[𝓝 (j.e k x)] fun z => (w z,H.c e (t (w z) * g⁻¹)) := by
      have ac : ContinuousAt r (j.e k x) := continuousAt_id.prodMk_nhds continuousAt_const
      filter_upwards [ac.eventually he] with z hz
      change f (r z) = (w z,H.c e (t (w z) * (H.c e).symm y * g⁻¹)) at hz
      rw [hy,mul_one] at hz
      exact hz
    have hdd := (hf.hasFDerivAt.comp (f := r) (j.e k x) da).unique (dd.congr_of_eventuallyEq hs)
    have hh := DFunLike.congr_fun hdd a
    change fderiv ℝ f q (a,0) =
      (a * j.jac k i x,a • j.jac k i x • U.principalDelta pr e i k x) at hh
    rw [smul_smul,mul_comm a] at hh
    exact hh
  have hvert : fderiv ℝ f q (0,b) = (0,adjointAt H e g b) := by
    let r := fun v : Z => (j.e k x,v)
    have da := (hasFDerivAt_const (𝕜 := ℝ) (j.e k x) y).prodMk (hasFDerivAt_id y)
    have dd := (hasFDerivAt_const (𝕜 := ℝ) (j.e i x) y).prodMk
      ((hc.conjugate_derivative g).restrictScalars ℝ)
    have hs : f ∘ r =ᶠ[𝓝 y] fun v => (j.e i x,conjugateChart H e g v) := by
      have ac : ContinuousAt r y := continuousAt_const.prodMk_nhds continuousAt_id
      filter_upwards [ac.eventually he] with v hv
      change f (r v) = (w (j.e k x),H.c e (t (w (j.e k x)) * (H.c e).symm v * g⁻¹)) at hv
      rw [hw,ht] at hv
      exact hv
    exact DFunLike.congr_fun ((hf.hasFDerivAt.comp (f := r) y da).unique
      (dd.congr_of_eventuallyEq hs)) b
  change fderiv ℝ f q (a,b) = _
  rw [show (a,b) = (0,b) + (a,0) by simp,map_add,hvert,hbase,Prod.mk_add_mk,zero_add]

include hc in
/-- Move the calculation at the unit section to any point of the fiber
by simultaneous right translation of the two charts. -/
theorem centered_carry (i k : κ) (p : P) (hi : A.π p ∈ (j.e i).source)
    (hk : A.π p ∈ (j.e k).source) (a : ℂ) (b : Z) :
    let x := A.π p
    let g := U.ratio pr i (U.sectionAt k x)
    (U.frameAtlas pr h).carry (U.centered pr e k p) (U.centered pr e i p) p (a,b) =
      (j.jac k i x * a,adjointAt H e g b + (j.jac k i x * a) • U.principalDelta pr e i k x) := by
  intro x g
  let B := U.frameAtlas pr h
  let s := U.sectionAt i x
  let q := axis H e (j.e k x)
  let m : κ × η × G := B.tr (k,e,1) g⁻¹
  have hq : q ∈ (B.c m).target :=
    ⟨(j.e k).map_source hk,(H.c e).map_source hc.identityChart⟩
  have he : (B.c m).symm q = s := by
    change A.R ((H.c e).symm (H.c e 1) * (1 * g⁻¹)) (U.σ k (j.e k x)) = _
    rw [(H.c e).left_inv hc.identityChart,one_mul,one_mul]
    change A.R g⁻¹ (U.sectionAt k x) = _
    rw [U.section_overlap pr i k x hi hk,pr.act]
    change A.R (g * g⁻¹) _ = _
    rw [mul_inv_cancel,pr.unit]
  have hm : s ∈ (B.c m).source := he ▸ (B.c m).map_target hq
  have hs : s ∈ (B.c (i,e,1)).source := by
    have hsi := U.unit_mem pr h hi hc.identityChart
    rwa [pr.unit] at hsi
  have eq : B.c m s = q := by rw [← he]; exact (B.c m).right_inv hq
  have hh : B.carry m (i,e,1) s (a,b) =
      (j.jac k i x * a,adjointAt H e g b + (j.jac k i x * a) • U.principalDelta pr e i k x) := by
    rw [Atlas.carry,eq]
    exact U.switch_differential pr h hc i k x hi hk a b
  have hratio : g * U.ratio pr k p = U.ratio pr i p := by
    symm
    apply U.ratio_eq pr hi
    rw [← pr.act]
    change p = A.R _ (A.R (U.ratio pr i (U.sectionAt k x)) (U.sectionAt i x))
    rw [← U.section_overlap pr i k x hi hk]
    exact (U.recover pr k p hk).symm
  have hm' : B.tr m (U.ratio pr i p) = U.centered pr e k p := by
    change (k,e,1 * g⁻¹ * U.ratio pr i p) = (k,e,U.ratio pr k p)
    rw [one_mul,← hratio,inv_mul_cancel_left]
  have hi' : B.tr (i,e,1) (U.ratio pr i p) = U.centered pr e i p := by
    change (i,e,1 * U.ratio pr i p) = _
    rw [one_mul]
    rfl
  have he' : B.R (U.ratio pr i p) s = p := U.recover pr i p hi
  have hv := B.carry_translate hm hs (U.ratio pr i p) (a,b)
  rw [hm',hi',he'] at hv
  exact hv.trans hh

end Marked.FramedAtlas

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect
