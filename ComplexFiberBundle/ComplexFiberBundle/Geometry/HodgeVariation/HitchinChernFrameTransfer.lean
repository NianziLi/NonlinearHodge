import ComplexFiberBundle.Geometry.HodgeVariation.MarkedSolutionDerivative
import ComplexFiberBundle.Geometry.HodgeVariation.FlatHodgeQuotient

/-!
Comparison of first variations on a marked family of Hitchin solutions.
The two atlases need not have holomorphic transition maps between them.
The first uses real coordinates and parallel frames of the central flat
connection. The second is a refinement by complex coordinates with
holomorphic principal frames. A frame change is specified at the central
parameter only, with the ordinary horizontal-frame ODE for D. No
comparison of derivatives of monodromies is part of the frame data.
-/
noncomputable section
open Complex LieAlgebra Filter
open scoped Manifold ContDiff Topology ComplexConjugate
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open NzLean.VariationNonabelianHodgeStructure.HarmonicAdjointSwap
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift.HiggsData
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
open ComplexFiberBundle.Geometry.HodgeVariation.MarkedHolonomyTangent
open ComplexFiberBundle.Geometry.HodgeVariation.ParallelConnectionVariation
open ComplexFiberBundle.Geometry.HodgeVariation.SemiharmonicLiftFlatClass
open ComplexFiberBundle.Geometry.HodgeVariation.SemiharmonicLiftFlatClass.ReducedSurface
open ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge

namespace ComplexFiberBundle.Geometry.HodgeVariation.ChernFrameTransfer
set_option maxHeartbeats 2700000
variable {X : Type*} [TopologicalSpace X] {p : X} {ι κ : Type*}
  {A : ParallelCover X p κ}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
  {G : Type*} [Group G] [TopologicalSpace G]
  [ChartedSpace V G]
  {F : ℝ → Transport X G} {D : Transport X G} {K : CompactForm V G}
  {j : CurveAtlas X ι} {L : Type*}
  [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
  {J : AdjointFrames j L} {P : HiggsData J} {D₀ : PrincipalJet J}
  [FiniteDimensional ℝ V]

/-- In holomorphic coordinates a Chern connection is specified by
its (1,0) part A and the usual product rule. No trace form or Killing
form is needed for transfer of parallel-frame derivatives. -/
structure CentralConnection (P : HiggsData J) where
  A : ι → ℂ → L
  formula : ∀ (i : ι) (z : ℂ), z ∈ (j.e i).target → ∀ (f : ℂ → L) (d : L),
    ChernAt P i f z d ↔ DzAt f z (d - ⁅A i z, f z⁆)

/-- The semisimple model with its Killing form is a special case. -/
def ofHitchin (C : HitchinConnection P D₀) : CentralConnection P :=
  ⟨C.A, chern_in_frame C⟩

variable {C : CentralConnection P}

/-- The change of real coordinates on the overlap of a complex and a
parallel chart. -/
def realChart (j : CurveAtlas X ι) (A : ParallelCover X p κ)
    (σ : ι → κ) (i : ι) (z : ℂ) : ℂ := A.chart (σ i) ((j.e i).symm z)

/-- Pair the frame map with a test covector, avoiding a choice of norm on L. -/
def row (e : V ≃ₗ[ℂ] L) (l : L →ₗ[ℂ] ℂ) : V →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap ((l.comp e.toLinearMap).restrictScalars ℝ)

omit [FiniteDimensional ℂ L] in
theorem row_apply (e : V ≃ₗ[ℂ] L) (l : L →ₗ[ℂ] ℂ) (v : V) :
    row e l v = l (e v) := rfl

def centerForm (C : CentralConnection P) (i : ι) (z v : ℂ) : L :=
  (starRingEnd ℂ v) • adjointPart P i z + v • (C.A i z + higgsPart P i z)

/-- Ordinary central parallel frames in the holomorphic charts. The last
equation is dE + ad(D) E = 0, tested by every linear functional. -/
structure Frames (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V]
    [ChartedSpace V G] (A : ParallelCover X p κ) (D : Transport X G)
    (C : CentralConnection P) where
  chart : ι → κ
  sub : ∀ i x, x ∈ (j.e i).source → x ∈ (A.chart (chart i)).source
  smooth : ∀ i z, z ∈ (j.e i).target → ContDiffAt ℝ ∞ (realChart j A chart i) z
  e : ι → ℂ → (V ≃ₗ[ℂ] L)
  smooth_e : ∀ i z, z ∈ (j.e i).target → ∀ l : L →ₗ[ℂ] ℂ,
    ContDiffAt ℝ ∞ (fun w => row (e i w) l) z
  glue : ∀ i k x, x ∈ (j.e i).source → x ∈ (j.e k).source → ∀ u : V,
    e i (j.e i x) (MarkedHolonomyTangent.adjoint V
      (D.go (A.turn (chart i) (chart k) (A.chart (chart i) x))) u)
      = J.g i k x (e k (j.e k x) u)
  parallel : ∀ i z, z ∈ (j.e i).target → ∀ (l : L →ₗ[ℂ] ℂ) (v : ℂ) (u : V),
    (fderiv ℝ (fun w => row (e i w) l) z v) u = - l ⁅centerForm C i z v, e i z u⁆

namespace Frames
variable (B : Frames V A D C)

def coord (i : ι) : ℂ → ℂ := realChart j A B.chart i

theorem coord_at (i : ι) (x : X) (hx : x ∈ (j.e i).source) :
    B.coord i (j.e i x) = A.chart (B.chart i) x := by
  unfold coord realChart
  rw [(j.e i).left_inv hx]

def localSection (s : AdSection V A D) (i : ι) (z : ℂ) : L :=
  B.e i z (s.coeff (B.chart i) (B.coord i z))

theorem localSection_glue (s : AdSection V A D) (i k : ι) (x : X)
    (hi : x ∈ (j.e i).source) (hk : x ∈ (j.e k).source) :
    B.localSection s i (j.e i x) = J.g i k x (B.localSection s k (j.e k x)) := by
  have hp : A.point (B.chart i) (A.chart (B.chart i) x) = x :=
    (A.chart (B.chart i)).left_inv (B.sub i x hi)
  have h := s.glue (B.chart i) (B.chart k) (A.chart (B.chart i) x)
    (hp.symm ▸ B.sub k x hk)
  unfold ParallelCover.cross at h
  rw [hp] at h
  unfold localSection
  rw [B.coord_at i x hi,B.coord_at k x hk,h,B.glue i k x hi hk]

def sectionValue (s : AdSection V A D) (i : ι) (z : ℂ) : L :=
  (j.e i).target.indicator (B.localSection s i) z

theorem section_mem (s : AdSection V A D) : B.sectionValue s ∈ forms J (fun _ => 1) := by
  refine ⟨?_,?_,?_⟩
  · intro i z hz
    exact Set.indicator_of_notMem hz _
  · intro i z hz l
    have hc : ContDiffAt ℝ ∞ (fun w => s.coeff (B.chart i) (B.coord i w)) z :=
      (s.smooth (B.chart i)).contDiffAt.comp z (B.smooth i z hz)
    apply ((B.smooth_e i z hz l).clm_apply hc).congr_of_eventuallyEq
    filter_upwards [(j.e i).open_target.mem_nhds hz] with w hw
    rw [sectionValue, Set.indicator_of_mem hw]
    rfl
  · intro i k x hi hk
    rw [sectionValue,sectionValue,Set.indicator_of_mem ((j.e i).map_source hi),
      Set.indicator_of_mem ((j.e k).map_source hk),one_smul,B.localSection_glue s i k x hi hk]

def toSection (s : AdSection V A D) : Sec J := ⟨B.sectionValue s,B.section_mem s⟩

theorem toSection_apply (s : AdSection V A D) (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) :
    (B.toSection s).val i z = B.localSection s i z :=
  Set.indicator_of_mem hz _

/-- Evaluation of a real one-form, after changing the base chart and the
adjoint frame. -/
def eval (a : AdForm V A D) (i : ι) (z v : ℂ) : L :=
  B.e i z (a.coeff (B.chart i) (B.coord i z) (fderiv ℝ (B.coord i) z v))

theorem section_rate (a : AdForm V A D) (s : AdSection V A D)
    (hs : ∀ i z, a.coeff i z = fderiv ℝ (s.coeff i) z)
    (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) (l : L →ₗ[ℂ] ℂ) :
    ∃ d : ℂ →L[ℝ] ℂ, HasFDerivAt (fun w => l ((B.toSection s).val i w)) d z ∧
      ∀ v, d v = l (B.eval a i z v) - l ⁅centerForm C i z v,(B.toSection s).val i z⁆ := by
  have he := ((B.smooth_e i z hz l).differentiableAt (by simp)).hasFDerivAt
  have hc : DifferentiableAt ℝ (B.coord i) z :=
    (B.smooth i z hz).differentiableAt (by simp)
  have hd := ((s.smooth (B.chart i)).contDiffAt (x:=B.coord i z)).differentiableAt (by simp)
  have h := he.clm_apply (hd.hasFDerivAt.comp z hc.hasFDerivAt)
  refine ⟨_,h.congr_of_eventuallyEq ?_,?_⟩
  · filter_upwards [(j.e i).open_target.mem_nhds hz] with w hw
    rw [B.toSection_apply s i w hw]; rfl
  · intro v
    rw [add_apply,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,
      B.parallel i z hz l, B.toSection_apply s i z hz, row_apply,eval,hs]
    rfl

/-- The two projections of a real one-form, before zero extension. -/
def piece (a : AdForm V A D) (i : ι) (z : ℂ) (c : ℂ) : L :=
  (2:ℂ)⁻¹ • (B.eval a i z 1 + c • B.eval a i z I)

private theorem complexParts (f : ℂ →L[ℝ] ℂ) (v : ℂ) :
    f v = (starRingEnd ℂ v) * ((2:ℂ)⁻¹ * (f 1 + I * f I)) +
      v * ((2:ℂ)⁻¹ * (f 1 + (-I) * f I)) := by
  have hv : v.re • (1:ℂ) + v.im • I = v := by
    rw [Complex.real_smul,Complex.real_smul,mul_one,Complex.re_add_im]
  calc
    _ = f (v.re • (1:ℂ) + v.im • I) := congrArg f hv.symm
    _ = _ := by
      rw [map_add,map_smul,map_smul,Complex.real_smul,Complex.real_smul,
        show starRingEnd ℂ v = (v.re:ℂ) - v.im * I by
          apply Complex.ext <;> simp]
      conv => rhs; arg 2; arg 1; rw [← Complex.re_add_im v]
      ring_nf
      simp [Complex.I_sq]

private theorem separate {x y : L} (h : ∀ l : L →ₗ[ℂ] ℂ, l x = l y) : x = y := by
  let e := Module.finBasis ℂ L
  apply e.repr.injective
  ext k
  exact h (e.coord k)

theorem split (a : AdForm V A D) (i : ι) (z v : ℂ) :
    B.eval a i z v = (starRingEnd ℂ v) • B.piece a i z I + v • B.piece a i z (-I) := by
  apply separate
  intro l
  let f := (row (B.e i z) l).comp ((a.coeff (B.chart i) (B.coord i z)).comp
    (fderiv ℝ (B.coord i) z))
  simp only [piece,map_add,map_smul,smul_eq_mul]
  exact complexParts f v

theorem eval_smooth (a : AdForm V A D) (i : ι) (z : ℂ)
    (hz : z ∈ (j.e i).target) (l : L →ₗ[ℂ] ℂ) (v : ℂ) :
    ContDiffAt ℝ ∞ (fun w => l (B.eval a i w v)) z := by
  have hd : ContDiffAt ℝ ∞ (B.coord i) z := B.smooth i z hz
  have hD : ContDiffAt ℝ ∞ (fderiv ℝ (B.coord i)) z :=
    hd.fderiv_right (by simp)
  have ha := (a.smooth (B.chart i)).contDiffAt.comp z hd
  exact (B.smooth_e i z hz l).clm_apply (ha.clm_apply (hD.clm_apply contDiffAt_const))

theorem coord_cross (i k : ι) (x : X)
    (hi : x ∈ (j.e i).source) (hk : x ∈ (j.e k).source) (v : ℂ) :
    fderiv ℝ (A.cross (B.chart i) (B.chart k)) (B.coord i (j.e i x))
      (fderiv ℝ (B.coord i) (j.e i x) v) =
      fderiv ℝ (B.coord k) (j.e k x) (j.jac i k x * v) := by
  let tr := fun z => j.e k ((j.e i).symm z)
  have htr : tr (j.e i x) = j.e k x := congrArg (j.e k) ((j.e i).left_inv hi)
  have e : A.cross (B.chart i) (B.chart k) ∘ B.coord i =ᶠ[𝓝 (j.e i x)]
      (B.coord k) ∘ tr := by
    have ht : Tendsto (j.e i).symm (𝓝 (j.e i x)) (𝓝 x) :=
      by
        have h := ((j.e i).continuousAt_symm ((j.e i).map_source hi)).tendsto
        rw [(j.e i).left_inv hi] at h
        exact h
    filter_upwards [ht ((j.e i).open_source.mem_nhds hi),
      ht ((j.e k).open_source.mem_nhds hk)] with z h₁ h₂
    simp only [Function.comp_apply,coord,realChart,ParallelCover.cross,ParallelCover.point,tr]
    rw [(A.chart (B.chart i)).left_inv (B.sub i _ h₁),(j.e k).left_inv h₂]
  have hp : A.point (B.chart i) (B.coord i (j.e i x)) = x := by
    rw [B.coord_at i x hi]
    exact (A.chart (B.chart i)).left_inv (B.sub i x hi)
  have hc : DifferentiableAt ℝ (A.cross (B.chart i) (B.chart k)) (B.coord i (j.e i x)) :=
    (A.smooth_change (B.chart i) (B.chart k) _ (show A.point (B.chart i) (B.coord i (j.e i x)) ∈ (A.chart (B.chart k)).source by
      rw [hp]; exact B.sub k x hk)).differentiableAt
      (by simp)
  have hx : DifferentiableAt ℝ (B.coord i) (j.e i x) :=
    (B.smooth i _ ((j.e i).map_source hi)).differentiableAt (by simp)
  have hy : DifferentiableAt ℝ (B.coord k) (tr (j.e i x)) := by
    rw [htr]
    exact (B.smooth k _ ((j.e k).map_source hk)).differentiableAt (by simp)
  have hd : HasDerivAt tr (j.jac i k x) (j.e i x) := (j.compatible i k x hi hk).hasDerivAt
  have d := (hc.hasFDerivAt.comp _ hx.hasFDerivAt).unique
    ((hy.hasFDerivAt.comp _ (hd.hasFDerivAt.restrictScalars ℝ)).congr_of_eventuallyEq e)
  have hv := congrArg (fun f : ℂ →L[ℝ] ℂ => f v) d
  rw [htr] at hv
  simpa [mul_comm] using hv

theorem eval_glue (a : AdForm V A D) (i k : ι) (x : X)
    (hi : x ∈ (j.e i).source) (hk : x ∈ (j.e k).source) (v : ℂ) :
    B.eval a i (j.e i x) v = J.g i k x (B.eval a k (j.e k x) (j.jac i k x * v)) := by
  have hp : A.point (B.chart i) (B.coord i (j.e i x)) = x := by
    rw [B.coord_at i x hi]
    exact (A.chart (B.chart i)).left_inv (B.sub i x hi)
  have e := a.glue (B.chart i) (B.chart k) (B.coord i (j.e i x))
    (hp.symm ▸ B.sub k x hk) (fderiv ℝ (B.coord i) (j.e i x) v)
  rw [B.coord_cross i k x hi hk v] at e
  have hcross : A.cross (B.chart i) (B.chart k) (B.coord i (j.e i x)) = B.coord k (j.e k x) := by
    rw [ParallelCover.cross,hp,B.coord_at k x hk]
  rw [hcross] at e
  unfold eval
  rw [e, B.coord_at i x hi, B.glue i k x hi hk]

omit [FiniteDimensional ℂ L] in
private theorem uniqueSplit {u v s t : L}
    (h : ∀ w : ℂ, (starRingEnd ℂ w) • u + w • v = (starRingEnd ℂ w) • s + w • t) :
    u = s ∧ v = t := by
  have h₁ := h 1
  have h₂ := h I
  simp only [map_one,one_smul] at h₁
  rw [Complex.conj_I,neg_smul,neg_smul] at h₂
  have hm := congrArg (fun u : L => (I:ℂ) • u) h₂
  simp only [smul_neg,smul_add,smul_smul,Complex.I_mul_I,neg_one_smul,neg_neg] at hm
  have e : (2:ℂ) • u = (2:ℂ) • s := by
    rw [two_smul,two_smul,show u+u=u+v+(u+ -v) by abel,hm,h₁]; abel
  have hu := (smul_right_injective L (two_ne_zero : (2:ℂ) ≠ 0)) e
  exact ⟨hu,add_left_cancel (hu ▸ h₁ : s + v = s + t)⟩

theorem piece_glue (a : AdForm V A D) (i k : ι) (x : X)
    (hi : x ∈ (j.e i).source) (hk : x ∈ (j.e k).source) :
    B.piece a i (j.e i x) I =
      (starRingEnd ℂ (j.jac i k x)) • J.g i k x (B.piece a k (j.e k x) I) ∧
    B.piece a i (j.e i x) (-I) =
      (j.jac i k x) • J.g i k x (B.piece a k (j.e k x) (-I)) := by
  apply uniqueSplit
  intro v
  rw [← B.split,B.eval_glue a i k x hi hk v,B.split a k,map_add,map_smul,map_smul,
    map_mul,smul_smul,smul_smul,mul_comm (starRingEnd ℂ v),mul_comm v]

def component (a : AdForm V A D) (c : ℂ) (i : ι) : ℂ → L :=
  (j.e i).target.indicator (fun z => B.piece a i z c)

theorem component_mem (a : AdForm V A D) (c : ℂ) (r : ℂ → ℂ)
    (h : ∀ i k x, x ∈ (j.e i).source → x ∈ (j.e k).source →
      B.piece a i (j.e i x) c = r (j.jac i k x) • J.g i k x (B.piece a k (j.e k x) c)) :
    B.component a c ∈ forms J r := by
  refine ⟨?_,?_,?_⟩
  · intro i z hz
    exact Set.indicator_of_notMem hz _
  · intro i z hz l
    have ha := B.eval_smooth a i z hz l 1
    have hb := B.eval_smooth a i z hz l I
    have hmi : ContDiffAt ℝ ∞ (fun _ : ℂ => (2:ℂ)⁻¹) z := contDiffAt_const
    have hmc : ContDiffAt ℝ ∞ (fun _ : ℂ => c) z := contDiffAt_const
    apply (hmi.mul (ha.add (hmc.mul hb))).congr_of_eventuallyEq
    filter_upwards [(j.e i).open_target.mem_nhds hz] with w hw
    rw [component, Set.indicator_of_mem hw]
    simp only [piece,map_smul,map_add,smul_eq_mul]
  · intro i k x hi hk
    rw [component,component,Set.indicator_of_mem ((j.e i).map_source hi),
      Set.indicator_of_mem ((j.e k).map_source hk)]
    exact h i k x hi hk

def oneForm (a : AdForm V A D) : OneForm J :=
  (⟨B.component a I, B.component_mem a I star (fun i k x hi hk =>
    (B.piece_glue a i k x hi hk).1)⟩,
   ⟨B.component a (-I), B.component_mem a (-I) id (fun i k x hi hk =>
    (B.piece_glue a i k x hi hk).2)⟩)

theorem oneForm_apply (a : AdForm V A D) (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target)
    (v : ℂ) : B.eval a i z v = (starRingEnd ℂ v) • (B.oneForm a).1.val i z +
      v • (B.oneForm a).2.val i z := by
  change _ = _ • B.component a I i z + _ • B.component a (-I) i z
  rw [component,component,Set.indicator_of_mem hz,Set.indicator_of_mem hz]
  exact B.split a i z v

theorem primitive (a : AdForm V A D) (s : AdSection V A D)
    (hs : ∀ i z, a.coeff i z = fderiv ℝ (s.coeff i) z) :
    Derivative P (B.toSection s) (B.oneForm a) := by
  intro i z hz
  rw [C.formula i z hz]
  let u := (B.toSection s).val i z
  let b := (B.oneForm a).1.val i z - ⁅adjointPart P i z,u⁆
  let c := (B.oneForm a).2.val i z - ⁅higgsPart P i z,u⁆ - ⁅C.A i z,u⁆
  have rate (l : L →ₗ[ℂ] ℂ) :
      ∃ d : ℂ →L[ℝ] ℂ, HasFDerivAt (fun w => l ((B.toSection s).val i w)) d z ∧
        ∀ v, d v = (starRingEnd ℂ v) * l b + v * l c := by
    obtain ⟨d,hd,e⟩ := B.section_rate a s hs i z hz l
    refine ⟨d,hd,fun v => ?_⟩
    rw [e v,B.oneForm_apply a i z hz v,centerForm,add_lie,smul_lie,smul_lie,add_lie]
    simp only [b,c,u,map_add,map_sub,map_smul,smul_eq_mul]
    ring
  constructor
  · intro l
    obtain ⟨d,hd,e⟩ := rate l
    refine ⟨d,hd,?_⟩
    rw [e 1,e I,Complex.conj_I,map_one]
    change _ = I * (_ - 2 * l b)
    ring
  · intro l
    obtain ⟨d,hd,e⟩ := rate l
    refine ⟨_,Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp z hd,?_⟩
    change starRingEnd ℂ (d I) = I * (starRingEnd ℂ (d 1) - 2 * (starRingEnd ℂ (l c)))
    rw [e 1,e I,Complex.conj_I,map_one]
    simp only [map_add,map_mul,map_one,map_neg,Complex.conj_I]
    ring

theorem gauge_change [IsTopologicalGroup G] [LieGroup 𝓘(ℂ,V) ∞ G] (a b : AdForm V A D) (h : flatClass a = flatClass b) :
    (exactForms P).mkQ (B.oneForm a) = (exactForms P).mkQ (B.oneForm b) := by
  obtain ⟨s,hs⟩ := (flatClass_eq_iff a b).mp h
  let c : AdForm V A D :=
    { coeff := fun i z => a.coeff i z - b.coeff i z
      smooth := fun i => (a.smooth i).sub (b.smooth i)
      glue := by
        intro i k z hz v
        simp only [sub_apply,a.glue i k z hz,b.glue i k z hz,map_sub] }
  have he : B.oneForm c = B.oneForm a - B.oneForm b := by
    apply form_ext
    intro i z hz
    apply uniqueSplit
    intro v
    rw [← B.oneForm_apply c i z hz v]
    change _ = _ • ((B.oneForm a).1.val i z - (B.oneForm b).1.val i z) +
      _ • ((B.oneForm a).2.val i z - (B.oneForm b).2.val i z)
    have eq : B.eval c i z v = B.eval a i z v - B.eval b i z v := by
      simp only [eval,c,sub_apply,map_sub]
    rw [eq,B.oneForm_apply a i z hz v,B.oneForm_apply b i z hz v,smul_sub,smul_sub]
    abel
  apply (class_eq_iff P _ _).mpr
  rw [← he]
  refine ⟨B.toSection s,B.primitive c s ?_⟩
  intro i z
  change a.coeff i z - b.coeff i z = _
  rw [hs]
  abel

end Frames

section Family
variable [IsTopologicalGroup G] [LieGroup 𝓘(ℂ,V) ∞ G]
variable (B : Frames V A (F 0) C) (W : HiggsCurve V A F)
  {R : ReducedSurface V A (F 0) K}

/-- In fixed holomorphic frames the central expression is D. The remaining
term uses the actual Chern, Higgs and compact-reduction family, corrected
to first order by the same infinitesimal principal automorphism Y. -/
def inHolomorphicFrame (Y : AutomorphismField V A (F 0)) (i : ι) (z v : ℂ)
    (t : ℝ) : L :=
  centerForm C i z v + B.e i z
    (W.pulledExpression Y (B.chart i) (B.coord i z) (fderiv ℝ (B.coord i) z v) t)

theorem center (hc : W.HitchinThrough R) (Y : AutomorphismField V A (F 0))
    (i : ι) (z v : ℂ) : inHolomorphicFrame B W Y i z v 0 = centerForm C i z v := by
  simp only [inHolomorphicFrame,HiggsCurve.pulledExpression,zero_smul,add_zero,
    hc.center.2.1,hc.center.2.2.1,hc.center.2.2.2,R.recombine,map_zero]

/-- Test the derivative of the *connection curve*, not a predicate on
its periods. This condition involves neither exact forms nor a quotient. -/
def IsRate (Y : AutomorphismField V A (F 0)) (b : OneForm J) : Prop :=
  ∀ i z, z ∈ (j.e i).target → ∀ (v : ℂ) (l : L →ₗ[ℂ] ℂ),
    HasDerivAt (fun t => l (inHolomorphicFrame B W Y i z v t))
      (l ((starRingEnd ℂ v) • b.1.val i z + v • b.2.val i z)) 0

omit [IsTopologicalGroup G] [LieGroup 𝓘(ℂ,V) ∞ G] in
theorem rate_unique (Y : AutomorphismField V A (F 0)) (b c : OneForm J)
    (hb : IsRate B W Y b) (hc : IsRate B W Y c) : b = c := by
  apply form_ext
  intro i z hz
  apply Frames.uniqueSplit
  intro v
  apply Frames.separate
  intro l
  exact (hb i z hz v l).unique (hc i z hz v l)

theorem measured (T : JointTriple R) (Y : AutomorphismField V A (F 0))
    (hy : W.Moves Y T.fields W.components) :
    ∃ a : AdForm V A (F 0), computed W T a ∧ IsRate B W Y (B.oneForm a) := by
  obtain ⟨a,ha⟩ := W.variation_form Y hy
  have hd (i : κ) (z v : ℂ) :
      HasDerivAt (W.pulledExpression Y i z v) (a.coeff i z v) 0 := by
    rw [ha]
    exact W.pulled_derivative Y hy i z v
  refine ⟨a,⟨Y,hy,hd⟩,?_⟩
  intro i z hz v l
  rw [← B.oneForm_apply a i z hz v]
  have h := ((row (B.e i z) l).hasFDerivAt.comp_hasDerivAt 0
    (hd (B.chart i) (B.coord i z) (fderiv ℝ (B.coord i) z v))).const_add (l (centerForm C i z v))
  simp only [inHolomorphicFrame,map_add]
  exact h

theorem same_rate_class (hc : W.HitchinThrough R) (S T : JointTriple R)
    (Y Z : AutomorphismField V A (F 0))
    (hy : W.Moves Y S.fields W.components) (hz : W.Moves Z T.fields W.components)
    (b c : OneForm J) (hb : IsRate B W Y b) (hd : IsRate B W Z c) :
    (exactForms P).mkQ b = (exactForms P).mkQ c := by
  obtain ⟨a,ha,h⟩ := measured B W S Y hy
  obtain ⟨a',ha',h'⟩ := measured B W T Z hz
  rw [rate_unique B W Y b _ hb h,rate_unique B W Z c _ hd h']
  exact B.gauge_change _ _ ((project_computed W hc ha).2.2.trans
    (project_computed W hc ha').2.2.symm)

theorem horizontal [ConnectedSpace X] (hc : W.HitchinThrough R)
    (ν : TeichTangent R.surface) (h : jointProjection W hc = R.lift ν)
    (T : JointTriple R) (Y : AutomorphismField V A (F 0))
    (hy : W.Moves Y T.fields W.components) (b : OneForm J) (hb : IsRate B W Y b) :
    (∃ s : Sec J, Derivative P s b) ∧ (exactForms P).mkQ b = 0 := by
  obtain ⟨a,ha,hb'⟩ := measured B W T Y hy
  have hz := ((exact_iff_lift W hc ha ν).mp h).2
  obtain ⟨s,hs⟩ := primitive_of_stationary a ((stationary_iff a).mpr hz)
  rw [rate_unique B W Y b _ hb hb']
  have hp := B.primitive a s hs
  refine ⟨⟨_,hp⟩,?_⟩
  rw [← LinearMap.mem_ker,Submodule.ker_mkQ]
  exact ⟨_,hp⟩

/-- Along an actual marked isomonodromic family, allow every choice of a
semiharmonic representative and of an infinitesimal pullback realizing it.
Existence of the derivative and of a primitive in the holomorphic frames
are proved, also when the original family derivative is not semiharmonic. -/
theorem markedFamilyFlatClass [ConnectedSpace G] [ConnectedSpace X]
    (hc : W.HitchinThrough R) (U : Set ℝ) (hu : U ∈ 𝓝 (0:ℝ))
    (hreg : ∀ γ : Path p p, ∀ t ∈ U, ContinuousAt (fun r => (F r).go γ) t ∧
      ContDiffAt ℝ ∞ (fun r => chartAt V ((F t).go γ) ((F r).go γ)) t)
    (hf : ∀ t ∈ U, markedCharacter p (F t) = markedCharacter p (F 0))
    (T : JointTriple R) (ht : R.Semiharmonic T.fields)
    (he : R.orbit T = R.centerCurve.jointClass W.components) :
    jointProjection W hc = R.lift T.nu.tangent ∧
    (∃ Y : AutomorphismField V A (F 0), W.Moves Y T.fields W.components) ∧
    ∀ Y : AutomorphismField V A (F 0), W.Moves Y T.fields W.components →
      (∀ i z v, inHolomorphicFrame B W Y i z v 0 = centerForm C i z v) ∧
      (∃! b : OneForm J, IsRate B W Y b) ∧
      ∀ b : OneForm J, IsRate B W Y b →
        (∃ s : Sec J, Derivative P s b) ∧ (exactForms P).mkQ b = 0 := by
  obtain ⟨_,_,⟨_,⟨Y,hY,_⟩⟩,_,_,_,hl,_⟩ :=
    markedSemiharmonicVariation W R hc T.nu.tangent T ht he
  have h := hl U hu hreg hf rfl
  refine ⟨h,⟨Y,hY⟩,?_⟩
  intro Z hZ
  obtain ⟨a,_,ha⟩ := measured B W T Z hZ
  exact ⟨center B W hc Z,⟨_,ha,fun b hb => rate_unique B W Z b _ hb ha⟩,
    horizontal B W hc _ h T Z hZ⟩

end Family
end ComplexFiberBundle.Geometry.HodgeVariation.ChernFrameTransfer
end
