import ComplexFiberBundle.Cohomology.KodairaSpencer.VanishingKodairaSpencerClass
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Abel

noncomputable section

open Filter
open scoped Manifold ContDiff Topology
open NonlinearHodge.PaperGeometry.AdaptedFrames

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2700000

namespace NzLean.ComplexGeometry.FiberDolbeault222

/-
Li–Sheng, arXiv:2602.13838v3, §2, Proposition 2.22
(prop:ks_conn_rep), Curvature classes.

We use the differential-geometric Čech definition of the Kodaira–Spencer
class in the proof of the proposition. The adapted charts, both kinds of
connection, their transformation law and the two base derivatives of the
transition functions are those of FiberKS223. All constructions take
place on the geometric fiber Atlas.Fiber f s.

The degree-one Čech–Dolbeault complex below uses the real Fréchet
derivative and its antilinear projection. The total differential of the
local vertical coefficient is the difference of the two representatives.
Comparison with the separate sheaf connecting map for holomorphic
submersions is outside this coordinate construction. The moduli geometry
and nonabelian Hodge comparison required by Theorem 1.16 remain separate.
-/

universe u

abbrev DegreeOne (A W : Type u) [NormedAddCommGroup W] [NormedSpace ℝ W] :=
  (A → A → W → W) × (A → W → (W →L[ℝ] W))

private theorem reverse_difference {W : Type u} [AddCommGroup W]
    {a b t : W} (h : b - a = t) : a - b = -t := by
  rw [← h]
  abel

private theorem sum_differences {W : Type u} [AddCommGroup W]
    {a b e t r : W} (h : b - a = t) (k : e - b = r) :
    e - a = t + r := by
  rw [← h, ← k]
  abel

private theorem telescope_difference {W : Type u} [AddCommGroup W]
    (x y z : W) : x - y + (y - z) = x - z := by
  abel

private theorem boundary_difference {W : Type u} [AddCommGroup W]
    {a b t : W} (h : t = a - b) : 0 - t = b - a := by
  rw [h]
  abel

variable {E B V : Type u}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

private theorem negate_overlap (L : V →L[ℝ] V) {a b x y : V}
    (h : b - a = L x - y) : a - b = L (-x) - (-y) := by
  rw [reverse_difference h, map_neg]
  abel

private theorem add_overlap (L : V →L[ℝ] V) {a b e x y z t : V}
    (h : b - a = L x - y) (k : e - b = L z - t) :
    e - a = L (x + z) - (y + t) := by
  rw [sum_differences h k, map_add]
  abel

private def applyL (v : E) : (E →L[ℝ] V) →L[ℝ] V :=
  (ContinuousLinearMap.id ℝ (E →L[ℝ] V)).flip v

private theorem smoothDeriv {g : E → V} {z : E}
    (h : ContDiffAt ℝ ∞ g z) : ContDiffAt ℝ ∞ (fderiv ℝ g) z :=
  h.fderiv_right (by simp)

private theorem schwarz {g : E → V} {z : E}
    (h : ContDiffAt ℝ ∞ g z) (v w : E) :
    fderiv ℝ (fderiv ℝ g) z v w = fderiv ℝ (fderiv ℝ g) z w v :=
  h.isSymmSndFDerivAt (by simp) v w

private def inFiber : V →L[ℝ] (B × V) :=
  (0 : V →L[ℝ] B).prod (ContinuousLinearMap.id ℝ V)

private theorem sliceD (t : B) (z : V) :
    HasFDerivAt (fun y : V => (t,y)) (inFiber (B := B)) z := by
  exact (hasFDerivAt_const (𝕜 := ℝ) t z).prodMk
    (ContinuousLinearMap.id ℝ V).hasFDerivAt

private theorem smoothSlice (t : B) (z : V) :
    ContDiffAt ℝ ∞ (fun y : V => (t,y)) z := by fun_prop

private def vertical (F : B × V → V) (t : B) (z : V) : V →L[ℝ] V :=
  (fderiv ℝ F (t,z)).comp inFiber

private theorem slice_deriv {F : B × V → V} {t : B} {z : V}
    (h : ContDiffAt ℝ ∞ F (t,z)) :
    HasFDerivAt (fun y : V => F (t,y)) (vertical F t z) z :=
  (h.differentiableAt (by simp)).hasFDerivAt.comp z (sliceD t z)

variable [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]

private def scalarL (a : ℂ) : V →L[ℝ] V :=
  (a • ContinuousLinearMap.id ℂ V).restrictScalars ℝ

private def antiProjection : (V →L[ℝ] V) →L[ℝ] (V →L[ℝ] V) :=
  let C := ContinuousLinearMap.compL ℝ V V V
  let J := scalarL (V := V) Complex.I
  (C (scalarL ((2 : ℂ)⁻¹))).comp
    (ContinuousLinearMap.id ℝ (V →L[ℝ] V) + (C J).comp (C.flip J))

/-- The fiber Dolbeault derivative of a tangent coefficient in a
holomorphic vertical coordinate frame. -/
def dBar (g : V → V) (z : V) : V →L[ℝ] V :=
  antiProjection (fderiv ℝ g z)

theorem dBar_apply (g : V → V) (z v : V) :
    dBar g z v = (2 : ℂ)⁻¹ • (fderiv ℝ g z v +
      Complex.I • fderiv ℝ g z (Complex.I • v)) := rfl

private theorem twiceI (v : V) : Complex.I • (Complex.I • v) = -v := by
  rw [smul_smul, Complex.I_mul_I, neg_one_smul]

private theorem half_map (T : V →L[ℝ] V) (v : V) :
    (2 : ℂ)⁻¹ • T v = T ((2 : ℂ)⁻¹ • v) := by
  have hh (w : V) : (2 : ℂ)⁻¹ • w + (2 : ℂ)⁻¹ • w = w := by
    rw [← two_smul ℂ, smul_smul, mul_inv_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0),
      one_smul]
  calc
    (2 : ℂ)⁻¹ • T v =
        (2 : ℂ)⁻¹ • T ((2 : ℂ)⁻¹ • v + (2 : ℂ)⁻¹ • v) := by rw [hh v]
    _ = T ((2 : ℂ)⁻¹ • v) := by rw [map_add, smul_add, hh]

private theorem bar_conj (g : V → V) (z v : V) :
    dBar g z (Complex.I • v) = -(Complex.I • dBar g z v) := by
  rw [dBar_apply, dBar_apply, twiceI, map_neg, smul_neg,
    smul_comm Complex.I ((2 : ℂ)⁻¹), smul_add Complex.I, twiceI]
  simp only [smul_add, smul_neg] <;> abel

private theorem bar_smooth {g : V → V} {z : V} (h : ContDiffAt ℝ ∞ g z) :
    ContDiffAt ℝ ∞ (dBar g) z :=
  (antiProjection (V := V)).contDiff.contDiffAt.comp z (smoothDeriv h)

private theorem bar_zero (z v : V) :
    dBar (fun _ : V => (0 : V)) z v = 0 := by
  rw [dBar_apply, (hasFDerivAt_const (𝕜 := ℝ) (0 : V) z).fderiv]
  simp

private theorem bar_neg {g : V → V} {z : V} (h : ContDiffAt ℝ ∞ g z) (v : V) :
    dBar (fun y => -g y) z v = -dBar g z v := by
  have ht : HasFDerivAt (fun y => -g y) (-(fderiv ℝ g z)) z :=
    (h.differentiableAt (by simp)).hasFDerivAt.neg
  unfold dBar
  rw [ht.fderiv, map_neg] <;> rfl

private theorem bar_add {g k : V → V} {z : V}
    (hg : ContDiffAt ℝ ∞ g z) (hk : ContDiffAt ℝ ∞ k z) (v : V) :
    dBar (fun y => g y + k y) z v = dBar g z v + dBar k z v := by
  have ht : HasFDerivAt (fun y => g y + k y)
      (fderiv ℝ g z + fderiv ℝ k z) z :=
    (hg.differentiableAt (by simp)).hasFDerivAt.add
      (hk.differentiableAt (by simp)).hasFDerivAt
  unfold dBar
  rw [ht.fderiv, map_add] <;> rfl

private theorem deriv_bar_eval {g : V → V} {z : V}
    (h : ContDiffAt ℝ ∞ g z) (w v : V) :
    fderiv ℝ (fun y => dBar g y w) z v =
      (2 : ℂ)⁻¹ • (fderiv ℝ (fderiv ℝ g) z v w +
        Complex.I • fderiv ℝ (fderiv ℝ g) z v (Complex.I • w)) := by
  let A := (applyL (V := V) w).comp (antiProjection (V := V))
  have hd := (smoothDeriv h).differentiableAt (by simp)
  have e := (A.hasFDerivAt.comp z hd.hasFDerivAt).fderiv
  exact congrArg (fun T : V →L[ℝ] V => T v) e

/-- Symmetry of the second real derivative gives the alternating
Dolbeault equation for the local form ∂̄g. -/
private theorem bar_square {g : V → V} {z : V}
    (h : ContDiffAt ℝ ∞ g z) (v w : V) :
    dBar (fun y => dBar g y w) z v = dBar (fun y => dBar g y v) z w := by
  rw [dBar_apply (fun y => dBar g y w) z v,
    dBar_apply (fun y => dBar g y v) z w,
    deriv_bar_eval h w v, deriv_bar_eval h w (Complex.I • v),
    deriv_bar_eval h v w, deriv_bar_eval h v (Complex.I • w),
    schwarz h v w, schwarz h v (Complex.I • w),
    schwarz h (Complex.I • v) w, schwarz h (Complex.I • v) (Complex.I • w)]
  simp only [smul_add, smul_comm Complex.I ((2 : ℂ)⁻¹)]
  abel

/-- Differentiate the vertical Cauchy–Riemann equation in an arbitrary
real direction, then commute the two real derivatives. -/
private theorem mixedCR {F : B × V → V} {p : B × V}
    (hf : ContDiffAt ℝ ∞ F p)
    (hc : ∀ᶠ y in 𝓝 p, ∀ w : V,
      fderiv ℝ F y (0,Complex.I • w) = Complex.I • fderiv ℝ F y (0,w))
    (v : V) (a : B × V) :
    fderiv ℝ (fderiv ℝ F) p (0,Complex.I • v) a =
      Complex.I • fderiv ℝ (fderiv ℝ F) p (0,v) a := by
  have hd := (smoothDeriv hf).differentiableAt (by simp)
  have he (w : V) : HasFDerivAt (fun y => fderiv ℝ F y (0,w))
      ((applyL (V := V) ((0 : B),w)).comp (fderiv ℝ (fderiv ℝ F) p)) p :=
    (applyL (V := V) ((0 : B),w)).hasFDerivAt.comp p hd.hasFDerivAt
  let J := scalarL (V := V) Complex.I
  have eq : (fun y => fderiv ℝ F y (0,Complex.I • v)) =ᶠ[𝓝 p]
      J ∘ (fun y => fderiv ℝ F y (0,v)) :=
    hc.mono (fun _ hy => hy v)
  have e := (he (Complex.I • v)).unique
    ((J.hasFDerivAt.comp p (he v)).congr_of_eventuallyEq eq)
  rw [schwarz hf (0,Complex.I • v) a, schwarz hf (0,v) a]
  exact congrArg (fun T : (B × V) →L[ℝ] V => T a) e

variable [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B]

/-- The phase is i for the holomorphic base direction and -i for the
antiholomorphic base direction. The output is the vertical (1,0) part. -/
def basePart (q : ℂ) (u : B) : ((B × V) →L[ℝ] V) →L[ℝ] V :=
  (scalarL (V := V) ((2 : ℂ)⁻¹)).comp
    (applyL (V := V) (u,(0 : V)) -
      (scalarL (V := V) Complex.I).comp (applyL (V := V) (q • u,(0 : V))))

theorem basePart_apply (q : ℂ) (u : B) (T : (B × V) →L[ℝ] V) :
    basePart q u T = (2 : ℂ)⁻¹ • (T (u,0) - Complex.I • T (q • u,0)) := rfl

private theorem base_closed (q : ℂ) (u : B)
    {F : B × V → V} {t : B} {z : V}
    (hf : ContDiffAt ℝ ∞ F (t,z))
    (hc : ∀ᶠ y in 𝓝 (t,z), ∀ w : V,
      fderiv ℝ F y (0,Complex.I • w) = Complex.I • fderiv ℝ F y (0,w)) :
    ContDiffAt ℝ ∞ (fun y => basePart q u (fderiv ℝ F (t,y))) z ∧
    ∀ v : V, dBar (fun y => basePart q u (fderiv ℝ F (t,y))) z v = 0 := by
  let P := basePart (V := V) q u
  let K : V →L[ℝ] ((B × V) →L[ℝ] V) :=
    (fderiv ℝ (fderiv ℝ F) (t,z)).comp inFiber
  have hd : HasFDerivAt (fun y : V => fderiv ℝ F (t,y)) K z :=
    ((smoothDeriv hf).differentiableAt (by simp)).hasFDerivAt.comp z (sliceD t z)
  constructor
  · exact P.contDiff.contDiffAt.comp z ((smoothDeriv hf).comp z (smoothSlice t z))
  · intro v
    have hm (a : B × V) : K (Complex.I • v) a = Complex.I • K v a :=
      mixedCR hf hc v a
    have hp : P (K (Complex.I • v)) = Complex.I • P (K v) := by
      change (2 : ℂ)⁻¹ • (K (Complex.I • v) (u,0) -
        Complex.I • K (Complex.I • v) (q • u,0)) =
        Complex.I • ((2 : ℂ)⁻¹ • (K v (u,0) - Complex.I • K v (q • u,0)))
      rw [hm (u,0), hm (q • u,0), smul_comm Complex.I ((2 : ℂ)⁻¹),
        smul_sub Complex.I]
    have hP : HasFDerivAt (fun y : V => P (fderiv ℝ F (t,y))) (P.comp K) z :=
      P.hasFDerivAt.comp z hd
    change dBar (fun y : V => P (fderiv ℝ F (t,y))) z v = 0
    rw [dBar_apply, hP.fderiv]
    change (2 : ℂ)⁻¹ • (P (K v) + Complex.I • P (K (Complex.I • v))) = 0
    rw [hp, twiceI, add_neg_cancel, smul_zero]

/-- The chain and product rules on a double intersection. The term from
differentiating the change of vertical frame has zero antilinear part. -/
private theorem bar_transport {F : B × V → V} {t : B} {z : V}
    {p g r : V → V} (hf : ContDiffAt ℝ ∞ F (t,z))
    (hc : ∀ᶠ y in 𝓝 (t,z), ∀ w : V,
      fderiv ℝ F y (0,Complex.I • w) = Complex.I • fderiv ℝ F y (0,w))
    (hp : ContDiffAt ℝ ∞ p (F (t,z))) (hg : ContDiffAt ℝ ∞ g z)
    (hr : ContDiffAt ℝ ∞ r z) (hr0 : ∀ w : V, dBar r z w = 0)
    (he : (fun y => p (F (t,y))) =ᶠ[𝓝 z]
      (fun y => r y + vertical F t y (g y))) (w : V) :
    dBar p (F (t,z)) (vertical F t z w) = vertical F t z (dBar g z w) := by
  let L := vertical F t z
  let K : V →L[ℝ] ((B × V) →L[ℝ] V) :=
    (fderiv ℝ (fderiv ℝ F) (t,z)).comp inFiber
  have hK : HasFDerivAt (fun y : V => fderiv ℝ F (t,y)) K z :=
    ((smoothDeriv hf).differentiableAt (by simp)).hasFDerivAt.comp z (sliceD t z)
  have hu : HasFDerivAt (fun y => ((0 : B),g y))
      ((inFiber (B := B) (V := V)).comp (fderiv ℝ g z)) z :=
    (inFiber (B := B) (V := V)).hasFDerivAt.comp z
      (hg.differentiableAt (by simp)).hasFDerivAt
  have hchain := (hp.differentiableAt (by simp)).hasFDerivAt.comp z (slice_deriv hf)
  have hprod := (hr.differentiableAt (by simp)).hasFDerivAt.add (hK.clm_apply hu)
  have heq := hchain.unique (hprod.congr_of_eventuallyEq he)
  have e (v : V) : fderiv ℝ p (F (t,z)) (L v) =
      fderiv ℝ r z v + (L (fderiv ℝ g z v) + K v (0,g z)) := by
    exact congrArg (fun T : V →L[ℝ] V => T v) heq
  have hi : ∀ v : V, L (Complex.I • v) = Complex.I • L v := hc.self_of_nhds
  have hkI : K (Complex.I • w) (0,g z) = Complex.I • K w (0,g z) :=
    mixedCR hf hc w (0,g z)
  have ed : fderiv ℝ p (F (t,z)) (L w) +
      Complex.I • fderiv ℝ p (F (t,z)) (Complex.I • L w) =
      (fderiv ℝ r z w + Complex.I • fderiv ℝ r z (Complex.I • w)) +
      L (fderiv ℝ g z w + Complex.I • fderiv ℝ g z (Complex.I • w)) := by
    rw [← hi w, e w, e (Complex.I • w), hkI, map_add,
      hi (fderiv ℝ g z (Complex.I • w))]
    simp only [smul_add, twiceI]
    abel
  change dBar p (F (t,z)) (L w) = L (dBar g z w)
  rw [dBar_apply p, ed, smul_add, ← dBar_apply r z w, hr0 w, zero_add]
  exact half_map L _

variable {X S ι : Type u} [TopologicalSpace X] [TopologicalSpace S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ,B) 1 S]

section Geometry

variable {f : X → S} (A : FiberKS223.Charts (B := B) (V := V) f ι)

/-- The vertical component of the actual total coordinate transition. -/
def verticalChange (i j : ι) : B × V → V :=
  (ContinuousLinearMap.snd ℝ B V) ∘ FiberKS223.transition A.chart i j

/-- The connection coefficient restricted to the fiber and evaluated on
the base vector, expressed in the local vertical coordinate. -/
def coefficient (s : S) (v : TangentSpace 𝓘(ℂ,B) s)
    (G : ι → B × V → (B →L[ℝ] V)) (i : ι) (z : V) : V :=
  G i (A.base i s,z) (A.baseVector i s v)

/-- Coordinate expression of the Kodaira–Spencer cochain. Its values
on the overlap are identified with the imported shift below. -/
def ksCech (s : S) (q : FiberKS223.LiftKind) (v : TangentSpace 𝓘(ℂ,B) s)
    (i j : ι) (z : V) : V :=
  basePart q.phase (A.baseVector j s v)
    (fderiv ℝ (verticalChange A i j) (A.base j s,z))

section Overlaps

variable {s : S}

private theorem alignedPoint {i : ι} (x : Atlas.Fiber f s)
    (hi : x.val ∈ (A.chart i).source) :
    (A.base i s,(A.chart i x.val).2) = A.chart i x.val := by
  have hs : f x.val = s := (FiberKS223.fiberPoints f s x).property
  have h := (A.over i x.val hi).2
  rw [hs] at h
  exact Prod.ext h.symm rfl

private theorem verticalDifferential {i j : ι} (x : X)
    (hi : x ∈ (A.chart i).source) (hj : x ∈ (A.chart j).source)
    (w : B × V) :
    fderiv ℝ (verticalChange A i j) (A.chart j x) w =
      (FiberKS223.changeD A.chart i j x w).2 := by
  have h := ((A.smooth i j x hi hj).differentiableAt (by simp)).hasFDerivAt
  have e := ((ContinuousLinearMap.snd ℝ B V).hasFDerivAt.comp (A.chart j x) h).fderiv
  exact congrArg (fun T : (B × V) →L[ℝ] V => T w) e

private theorem crAt {i j : ι} (x : X)
    (hi : x ∈ (A.chart i).source) (hj : x ∈ (A.chart j).source) (w : V) :
    fderiv ℝ (verticalChange A i j) (A.chart j x) (0,Complex.I • w) =
      Complex.I • fderiv ℝ (verticalChange A i j) (A.chart j x) (0,w) := by
  obtain ⟨L,hL⟩ := A.vertical i j x hi hj
  have h (v : V) : fderiv ℝ (verticalChange A i j) (A.chart j x) (0,v) = L v :=
    (verticalDifferential A x hi hj (0,v)).trans (congrArg Prod.snd (hL v))
  rw [h,h,map_smul]

private theorem near_overlap {i j : ι} (x : X)
    (hi : x ∈ (A.chart i).source) (hj : x ∈ (A.chart j).source) :
    ∀ᶠ y in 𝓝 (A.chart j x), ∃ p : X,
      p ∈ (A.chart i).source ∧ p ∈ (A.chart j).source ∧ A.chart j p = y := by
  have hmem : (A.chart j).symm (A.chart j x) ∈ (A.chart i).source := by
    rw [(A.chart j).left_inv hj]
    exact hi
  have hn : ∀ᶠ y in 𝓝 (A.chart j x), (A.chart j).symm y ∈ (A.chart i).source :=
    ((A.chart j).symm.continuousAt ((A.chart j).map_source hj)).eventually
      ((A.chart i).open_source.mem_nhds hmem)
  filter_upwards [hn, (A.chart j).open_target.mem_nhds ((A.chart j).map_source hj)] with y hy ht
  exact ⟨(A.chart j).symm y,hy,(A.chart j).symm.map_source ht,(A.chart j).right_inv ht⟩

private theorem near_on_fiber {i j : ι} (x : Atlas.Fiber f s)
    (hi : x.val ∈ (A.chart i).source) (hj : x.val ∈ (A.chart j).source) :
    ∀ᶠ z in 𝓝 (A.chart j x.val).2, ∃ p : Atlas.Fiber f s,
      p.val ∈ (A.chart i).source ∧ p.val ∈ (A.chart j).source ∧
        A.chart j p.val = (A.base j s,z) := by
  have hs : f x.val = s := (FiberKS223.fiberPoints f s x).property
  have hb := (A.over j x.val hj).1
  rw [hs] at hb
  have hn := near_overlap A x.val hi hj
  rw [← alignedPoint A x hj] at hn
  have ht : ContinuousAt (fun z : V => (A.base j s,z)) (A.chart j x.val).2 :=
    (smoothSlice (A.base j s) (A.chart j x.val).2).continuousAt
  filter_upwards [ht.eventually hn] with z hz
  obtain ⟨p,hpi,hpj,hp⟩ := hz
  have hp' := A.over j p hpj
  have he : A.base j (f p) = A.base j s := hp'.2.symm.trans (congrArg Prod.fst hp)
  have he' := congrArg (A.base j).symm he
  rw [(A.base j).left_inv hp'.1, (A.base j).left_inv hb] at he'
  exact ⟨(FiberKS223.fiberPoints f s).symm ⟨p,he'⟩,hpi,hpj,hp⟩

private theorem verticalJet {i j : ι} (x : Atlas.Fiber f s)
    (hi : x.val ∈ (A.chart i).source) (hj : x.val ∈ (A.chart j).source) :
    ContDiffAt ℝ ∞ (verticalChange A i j) (A.base j s,(A.chart j x.val).2) ∧
    (∀ᶠ p in 𝓝 (A.base j s,(A.chart j x.val).2), ∀ w : V,
      fderiv ℝ (verticalChange A i j) p (0,Complex.I • w) =
        Complex.I • fderiv ℝ (verticalChange A i j) p (0,w)) := by
  rw [alignedPoint A x hj]
  constructor
  · exact (ContinuousLinearMap.snd ℝ B V).contDiff.contDiffAt.comp (A.chart j x.val)
      (A.smooth i j x.val hi hj)
  · filter_upwards [near_overlap A x.val hi hj] with y hy
    obtain ⟨p,hpi,hpj,hp⟩ := hy
    rw [← hp]
    exact crAt A p hpi hpj

private theorem transition_value {j : ι} (x : Atlas.Fiber f s)
    (hj : x.val ∈ (A.chart j).source) (i : ι) :
    verticalChange A i j (A.base j s,(A.chart j x.val).2) = (A.chart i x.val).2 := by
  rw [alignedPoint A x hj]
  change (A.chart i ((A.chart j).symm (A.chart j x.val))).2 = (A.chart i x.val).2
  rw [(A.chart j).left_inv hj]

private theorem transition_jac {i j : ι} (x : Atlas.Fiber f s)
    (hi : x.val ∈ (A.chart i).source) (hj : x.val ∈ (A.chart j).source) :
    vertical (verticalChange A i j) (A.base j s) (A.chart j x.val).2 =
      A.fiberD i j x.val := by
  unfold vertical
  rw [alignedPoint A x hj]
  apply ContinuousLinearMap.ext
  intro w
  exact verticalDifferential A x.val hi hj (0,w)

/-- The two coordinate formulas are the actual transition derivatives
used in the geometric Kodaira–Spencer cocycle of FiberKS223. -/
theorem ksCech_at (q : FiberKS223.LiftKind) (v : TangentSpace 𝓘(ℂ,B) s)
    (i j : ι) (x : Atlas.Fiber f s) (hi : x.val ∈ (A.chart i).source)
    (hj : x.val ∈ (A.chart j).source) :
    ksCech A s q v i j (A.chart j x.val).2 = A.shift s q i j x v := by
  have e (w : B) : fderiv ℝ (verticalChange A i j) (A.chart j x.val) (w,0) =
      A.horizontalD i j x.val w :=
    verticalDifferential A x.val hi hj (w,0)
  unfold ksCech FiberKS223.Charts.shift
  rw [alignedPoint A x hj, basePart_apply, e (A.baseVector j s v),
    e (q.phase • A.baseVector j s v)]

end Overlaps

/-
The degree-one total complex on the adapted cover of the fiber.
In a pair (a,b), a is a Čech one-cochain in the first vertical frame,
written as a function of the second vertical coordinate. The family b
consists of local tangent-valued (0,1)-forms. The three differential
equations are δa = 0, ∂̄b = 0, and δb = ∂̄a. All equations are tested
on the actual intersections, so values of extensions outside them do
not enter the cohomology.
-/

section Cohomology

variable (s : S)

def SmoothZero (g : ι → V → V) : Prop :=
  ∀ (i : ι) (x : Atlas.Fiber f s), x.val ∈ (A.chart i).source →
    ContDiffAt ℝ ∞ (g i) (A.chart i x.val).2

def TotalClosed (p : DegreeOne ι V) : Prop :=
  (∀ (i j : ι) (x : Atlas.Fiber f s),
    x.val ∈ (A.chart i).source → x.val ∈ (A.chart j).source →
    ContDiffAt ℝ ∞ (p.1 i j) (A.chart j x.val).2) ∧
  (∀ (i j k : ι) (x : Atlas.Fiber f s),
    x.val ∈ (A.chart i).source → x.val ∈ (A.chart j).source →
    x.val ∈ (A.chart k).source →
    p.1 i j (A.chart j x.val).2 + A.fiberD i j x.val (p.1 j k (A.chart k x.val).2) =
      p.1 i k (A.chart k x.val).2) ∧
  (∀ (i : ι) (x : Atlas.Fiber f s), x.val ∈ (A.chart i).source →
    ContDiffAt ℝ ∞ (p.2 i) (A.chart i x.val).2 ∧
    (∀ w : V, p.2 i (A.chart i x.val).2 (Complex.I • w) =
      -(Complex.I • p.2 i (A.chart i x.val).2 w)) ∧
    ∀ v w : V, dBar (fun z => p.2 i z w) (A.chart i x.val).2 v =
      dBar (fun z => p.2 i z v) (A.chart i x.val).2 w) ∧
  (∀ (i j : ι) (x : Atlas.Fiber f s),
    x.val ∈ (A.chart i).source → x.val ∈ (A.chart j).source → ∀ w : V,
    A.fiberD i j x.val (p.2 j (A.chart j x.val).2 w) -
      p.2 i (A.chart i x.val).2 (A.fiberD i j x.val w) =
        dBar (p.1 i j) (A.chart j x.val).2 w)

/-- The difference q - p is the total differential of a smooth
zero-cochain, with the convention (δg)ᵢⱼ = gⱼ - gᵢ. -/
def ExactDifference (p q : DegreeOne ι V) : Prop :=
  ∃ g : ι → V → V, SmoothZero A s g ∧
    (∀ (i j : ι) (x : Atlas.Fiber f s),
      x.val ∈ (A.chart i).source → x.val ∈ (A.chart j).source →
      q.1 i j (A.chart j x.val).2 - p.1 i j (A.chart j x.val).2 =
        A.fiberD i j x.val (g j (A.chart j x.val).2) - g i (A.chart i x.val).2) ∧
    (∀ (i : ι) (x : Atlas.Fiber f s), x.val ∈ (A.chart i).source → ∀ w : V,
      q.2 i (A.chart i x.val).2 w - p.2 i (A.chart i x.val).2 w =
        dBar (g i) (A.chart i x.val).2 w)

/-- Restriction of equivalence modulo total boundaries along a map
into degree-one cochains. -/
def modTotal {P : Type u} (view : P → DegreeOne ι V) : Setoid P where
  r p q := ExactDifference A s (view p) (view q)
  iseqv := by
    constructor
    · intro p
      refine ⟨fun _ _ => 0, fun _ _ _ => contDiffAt_const, ?_, ?_⟩
      · intro i j x hi hj
        simp only [map_zero, sub_self]
      · intro i x hi w
        rw [sub_self, bar_zero]
    · intro p q h
      obtain ⟨g,hg,he,hb⟩ := h
      refine ⟨fun i z => -g i z, fun i x hi => (hg i x hi).neg, ?_, ?_⟩
      · intro i j x hi hj
        exact negate_overlap (A.fiberD i j x.val) (he i j x hi hj)
      · intro i x hi w
        exact (reverse_difference (hb i x hi w)).trans (bar_neg (hg i x hi) w).symm
    · intro p q r h k
      obtain ⟨g,hg,he,hb⟩ := h
      obtain ⟨l,hl,ke,kb⟩ := k
      refine ⟨fun i z => g i z + l i z,
        fun i x hi => (hg i x hi).add (hl i x hi), ?_, ?_⟩
      · intro i j x hi hj
        exact add_overlap (A.fiberD i j x.val) (he i j x hi hj) (ke i j x hi hj)
      · intro i x hi w
        exact (sum_differences (hb i x hi w) (kb i x hi w)).trans
          (bar_add (hg i x hi) (hl i x hi) w).symm

abbrev TotalCycles := {p : DegreeOne ι V // TotalClosed A s p}

/-- For (a,0) the mixed equation says that the Čech coefficients are
holomorphic in the fiber variables. -/
abbrev CechCycles := {a : ι → ι → V → V // TotalClosed A s (a,0)}

/-- For (0,b) the mixed equation is the coordinate agreement of the
local forms. The alternating derivative equation is their closedness. -/
abbrev DolbeaultCycles :=
  {b : ι → V → (V →L[ℝ] V) // TotalClosed A s (0,b)}

def totalSetoid : Setoid (TotalCycles A s) :=
  modTotal A s (fun p : TotalCycles A s => p.val)

/-- Between pure Čech cycles a total primitive has ∂̄g = 0. -/
def cechSetoid : Setoid (CechCycles A s) :=
  modTotal A s (fun p : CechCycles A s => (p.val,0))

/-- Between pure Dolbeault cycles a total primitive has δg = 0.
It is therefore a global smooth vertical tangent field on the fiber. -/
def dolbeaultSetoid : Setoid (DolbeaultCycles A s) :=
  modTotal A s (fun p : DolbeaultCycles A s => (0,p.val))

abbrev TotalH1 := Quotient (totalSetoid A s)
abbrev CechH1 := Quotient (cechSetoid A s)
abbrev DolbeaultH1 := Quotient (dolbeaultSetoid A s)

def cechInTotal : CechH1 A s → TotalH1 A s := by
  refine Quotient.lift (fun a : CechCycles A s =>
    Quotient.mk (totalSetoid A s) ⟨(a.val,0),a.property⟩) ?_
  intro a b h
  apply Quotient.sound
  exact h

def dolbeaultInTotal : DolbeaultH1 A s → TotalH1 A s := by
  refine Quotient.lift (fun b : DolbeaultCycles A s =>
    Quotient.mk (totalSetoid A s) ⟨(0,b.val),b.property⟩) ?_
  intro a b h
  apply Quotient.sound
  exact h

/-- Equality in the total complex detects equality of Dolbeault classes. -/
theorem dolbeaultInTotal_injective : Function.Injective (dolbeaultInTotal A s) := by
  intro x y
  refine Quotient.inductionOn x ?_
  intro b
  refine Quotient.inductionOn y ?_
  intro c h
  change Quotient.mk (totalSetoid A s) ⟨(0,b.val),b.property⟩ =
    Quotient.mk (totalSetoid A s) ⟨(0,c.val),c.property⟩ at h
  have e := Quotient.exact h
  apply Quotient.sound
  exact e

/-- The actual overlap cochain θ is represented by the global Dolbeault
form b when its coordinate expressions and b are cycles whose classes
agree in degree one of the Čech–Dolbeault total complex. -/
def Represents (θ : ι → ι → Atlas.Fiber f s → V)
    (b : ι → V → (V →L[ℝ] V)) : Prop :=
  ∃ a : ι → ι → V → V,
    (∀ (i j : ι) (x : Atlas.Fiber f s),
      x.val ∈ (A.chart i).source → x.val ∈ (A.chart j).source →
      a i j (A.chart j x.val).2 = θ i j x) ∧
    ∃ ha : TotalClosed A s (a,0), ∃ hb : TotalClosed A s (0,b),
      cechInTotal A s (Quotient.mk (cechSetoid A s) ⟨a,ha⟩) =
        dolbeaultInTotal A s (Quotient.mk (dolbeaultSetoid A s) ⟨b,hb⟩)

end Cohomology

section Comparison

private theorem glue_at {s : S} {g : ι → V → V} (hg : SmoothZero A s g)
    (i j : ι) (a : V → V)
    (law : ∀ y : Atlas.Fiber f s, y.val ∈ (A.chart i).source →
      y.val ∈ (A.chart j).source →
      g i (A.chart i y.val).2 = a (A.chart j y.val).2 +
        A.fiberD i j y.val (g j (A.chart j y.val).2))
    (x : Atlas.Fiber f s) (hi : x.val ∈ (A.chart i).source)
    (hj : x.val ∈ (A.chart j).source)
    (hol : ContDiffAt ℝ ∞ a (A.chart j x.val).2 ∧
      ∀ w : V, dBar a (A.chart j x.val).2 w = 0)
    (w : V) :
    dBar (g i) (A.chart i x.val).2 (A.fiberD i j x.val w) =
      A.fiberD i j x.val (dBar (g j) (A.chart j x.val).2 w) := by
  have he : (fun z => g i (verticalChange A i j (A.base j s,z))) =ᶠ[𝓝 (A.chart j x.val).2]
      (fun z => a z + vertical (verticalChange A i j) (A.base j s) z (g j z)) := by
    filter_upwards [near_on_fiber A x hi hj] with z hz
    obtain ⟨p,hpi,hpj,hp⟩ := hz
    have e : (A.chart j p.val).2 = z := congrArg Prod.snd hp
    rw [← e, transition_value A p hpj i, transition_jac A p hpi hpj]
    exact law p hpi hpj
  have hp : ContDiffAt ℝ ∞ (g i)
      (verticalChange A i j (A.base j s,(A.chart j x.val).2)) := by
    rw [transition_value A x hj i]
    exact hg i x hi
  obtain ⟨hf,hc⟩ := verticalJet A x hi hj
  have h := bar_transport hf hc hp (hg j x hj) hol.1 hol.2 he w
  rw [transition_value A x hj i, transition_jac A x hi hj] at h
  exact h

private theorem one_direction (s : S) {q : FiberKS223.LiftKind}
    (n : A.Connection q) (v : TangentSpace 𝓘(ℂ,B) s) :
    Represents A s (fun i j x => A.shift s q i j x v)
      (fun i => dBar (coefficient A s v n.gamma i)) := by
  let g := coefficient A s v n.gamma
  let a := ksCech A s q v
  let b : ι → V → (V →L[ℝ] V) := fun i => dBar (g i)
  have hg : SmoothZero A s g := by
    intro i x hi
    have hs : ContDiffAt ℝ ∞ (n.gamma i) (A.base i s,(A.chart i x.val).2) := by
      rw [alignedPoint A x hi]
      exact (n.smooth i).1.contDiffAt
        ((A.chart i).open_target.mem_nhds ((A.chart i).map_source hi))
    exact (applyL (V := V) (A.baseVector i s v)).contDiff.contDiffAt.comp
      (A.chart i x.val).2
      (hs.comp (A.chart i x.val).2 (smoothSlice (A.base i s) (A.chart i x.val).2))
  -- The imported transformation law is derived from agreement of both
  -- real components of the full complexified horizontal lift.
  have law (i j : ι) (x : Atlas.Fiber f s) (hi : x.val ∈ (A.chart i).source)
      (hj : x.val ∈ (A.chart j).source) :
      g i (A.chart i x.val).2 = a i j (A.chart j x.val).2 +
        A.fiberD i j x.val (g j (A.chart j x.val).2) := by
    have h := A.gamma_change n s i j x hi hj v
    rw [← ksCech_at A q v i j x hi hj] at h
    exact h
  have diff (i j : ι) (x : Atlas.Fiber f s) (hi : x.val ∈ (A.chart i).source)
      (hj : x.val ∈ (A.chart j).source) :
      a i j (A.chart j x.val).2 = g i (A.chart i x.val).2 -
        A.fiberD i j x.val (g j (A.chart j x.val).2) :=
    eq_sub_of_add_eq (law i j x hi hj).symm
  have hol (i j : ι) (x : Atlas.Fiber f s) (hi : x.val ∈ (A.chart i).source)
      (hj : x.val ∈ (A.chart j).source) :
      ContDiffAt ℝ ∞ (a i j) (A.chart j x.val).2 ∧
        ∀ w : V, dBar (a i j) (A.chart j x.val).2 w = 0 := by
    obtain ⟨hf,hc⟩ := verticalJet A x hi hj
    exact base_closed q.phase (A.baseVector j s v) hf hc
  have hC : TotalClosed A s (a,0) := by
    refine ⟨fun i j x hi hj => (hol i j x hi hj).1, ?_, ?_, ?_⟩
    · intro i j l x hi hj hl
      change a i j (A.chart j x.val).2 +
        A.fiberD i j x.val (a j l (A.chart l x.val).2) = a i l (A.chart l x.val).2
      rw [diff i j x hi hj, diff j l x hj hl, diff i l x hi hl,
        map_sub, A.fiberD_chain i j l x.val hi hj hl]
      exact telescope_difference _ _ _
    · intro i x hi
      refine ⟨?_,?_,?_⟩
      · change ContDiffAt ℝ ∞ (fun _ : V => (0 : V →L[ℝ] V)) (A.chart i x.val).2
        exact contDiffAt_const
      · intro w
        change (0 : V) = -(Complex.I • (0 : V))
        simp
      · intro w r
        change dBar (fun _ : V => (0 : V)) (A.chart i x.val).2 w =
          dBar (fun _ : V => (0 : V)) (A.chart i x.val).2 r
        rw [bar_zero, bar_zero]
    · intro i j x hi hj w
      change A.fiberD i j x.val (0 : V) - 0 = dBar (a i j) (A.chart j x.val).2 w
      rw [map_zero, sub_zero, (hol i j x hi hj).2 w]
  have hD : TotalClosed A s (0,b) := by
    refine ⟨?_,?_,?_,?_⟩
    · intro i j x hi hj
      change ContDiffAt ℝ ∞ (fun _ : V => (0 : V)) (A.chart j x.val).2
      exact contDiffAt_const
    · intro i j l x hi hj hl
      change (0 : V) + A.fiberD i j x.val 0 = 0
      rw [map_zero, zero_add]
    · intro i x hi
      exact ⟨bar_smooth (hg i x hi), bar_conj (g i) (A.chart i x.val).2,
        bar_square (hg i x hi)⟩
    · intro i j x hi hj w
      change A.fiberD i j x.val (dBar (g j) (A.chart j x.val).2 w) -
        dBar (g i) (A.chart i x.val).2 (A.fiberD i j x.val w) =
          dBar (fun _ : V => (0 : V)) (A.chart j x.val).2 w
      rw [bar_zero, sub_eq_zero]
      exact (glue_at A hg i j (a i j) (law i j) x hi hj (hol i j x hi hj) w).symm
  -- The primitive σ is the family of vertical coefficients g. Its
  -- total differential is (δσ,∂̄σ) = (-θ,b) = (0,b) - (θ,0).
  refine ⟨a, ?_, hC, hD, ?_⟩
  · intro i j x hi hj
    exact ksCech_at A q v i j x hi hj
  · change Quotient.mk (totalSetoid A s) ⟨(a,0),hC⟩ =
      Quotient.mk (totalSetoid A s) ⟨(0,b),hD⟩
    apply Quotient.sound
    change ExactDifference A s (a,0) (0,b)
    refine ⟨g,hg,?_,?_⟩
    · intro i j x hi hj
      change (0 : V) - a i j (A.chart j x.val).2 =
        A.fiberD i j x.val (g j (A.chart j x.val).2) - g i (A.chart i x.val).2
      exact boundary_difference (diff i j x hi hj)
    · intro i x hi w
      change dBar (g i) (A.chart i x.val).2 w - 0 = dBar (g i) (A.chart i x.val).2 w
      exact sub_zero _

end Comparison

end Geometry

/-- Proposition 2.22. The two assertions quantify independently over
(1,0)-connections and (0,1)-connections on the given complex fiber atlas.
The imported shift is the Čech representative of ρ. In the second
assertion the conjugate base tangent is stored in its underlying real
model. Taking v to be a coordinate vector gives the two directions of
the paper. Evaluating dBar on vertical coordinate vectors gives exactly
the coefficients ∂Γᵅ/∂z̄ᵝ of dz̄ᵝ ⊗ ∂ᵅ. Neither connection is assumed
to have fiberwise holomorphic coefficients. -/
theorem proposition222 (f : X → S)
    (A : FiberKS223.Charts (B := B) (V := V) f ι) (s : S) :
    (∀ (n : A.Connection .oneZero) (v : TangentSpace 𝓘(ℂ,B) s),
      Represents A s (fun i j x => A.shift s .oneZero i j x v)
        (fun i => dBar (coefficient A s v n.gamma i))) ∧
    (∀ (n : A.Connection .zeroOne) (v : TangentSpace 𝓘(ℂ,B) s),
      Represents A s (fun i j x => A.shift s .zeroOne i j x v)
        (fun i => dBar (coefficient A s v n.gamma i))) := by
  constructor
  · intro n v
    exact one_direction A s n v
  · intro n v
    exact one_direction A s n v

end NzLean.ComplexGeometry.FiberDolbeault222

end
