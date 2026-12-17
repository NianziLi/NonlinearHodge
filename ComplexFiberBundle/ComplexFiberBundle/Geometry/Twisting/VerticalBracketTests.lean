import ComplexFiberBundle.Geometry.Twisting.RelativeKoszulBrackets
import ComplexFiberBundle.Geometry.Twisting.BundleChartDifferentials
import Mathlib.Analysis.Normed.Module.FiniteDimension

namespace ComplexFiberBundle.Geometry.Twisting.TwistedLifts

noncomputable section

open Filter TopologicalSpace
open scoped Manifold ContDiff Topology BigOperators
open NzLean.DifferentialGeometry.Bundle214
open NzLean.ComplexGeometry.Definition21

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

/- Li–Sheng, Definition 2.1 and Lemma 6.8.
A smooth local representative of the given Dolbeault splitting supplies
a local right inverse of df. Subtracting its horizontal component from
an arbitrary local tangent field gives the required vertical extension.
Thus no parameter-dependent choice of holomorphic fiber coordinates is
needed. The lifting conditions below use membership of the unprojected
complex Lie bracket in P.T01. -/

universe u v w z

variable {B F : Type u} {X : Type v} {S : Type w} {Y : Type z}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × F) X] [IsManifold 𝓘(ℝ, B × F) ∞ X]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace F Y] [IsManifold 𝓘(ℝ, F) ∞ Y]
  (P : ComplexFiberBundleOver B F X S Y)

/-- Smoothness on the individual columns gives smooth evaluation on a
varying argument, by expansion in a finite complex basis and its i-multiple. -/
private theorem smooth_evaluation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E → B →ₗ[ℝ] E) (p : E) (k : E → B)
    (ha : ∀ b : B, ContDiffAt ℝ ∞ (fun q => A q b) p)
    (hk : ContDiffAt ℝ ∞ k p) :
    ContDiffAt ℝ ∞ (fun q => A q (k q)) p := by
  classical
  let e := Module.finBasis ℂ B
  let G (i : Fin (Module.finrank ℂ B)) (q : E) : E :=
    (e.repr (k q) i).re • A q (e i) +
      (e.repr (k q) i).im • A q (Complex.I • e i)
  have hG (i : Fin (Module.finrank ℂ B)) : ContDiffAt ℝ ∞ (G i) p := by
    let L : B →L[ℂ] ℂ := ⟨e.coord i, (e.coord i).continuous_of_finiteDimensional⟩
    let Lr := L.restrictScalars ℝ
    have hr : ContDiffAt ℝ ∞ (Complex.reCLM.comp Lr) (k p) :=
      (Complex.reCLM.comp Lr).contDiff.contDiffAt
    have hi : ContDiffAt ℝ ∞ (Complex.imCLM.comp Lr) (k p) :=
      (Complex.imCLM.comp Lr).contDiff.contDiffAt
    exact ((hr.comp p hk).smul (ha (e i))).add
      ((hi.comp p hk).smul (ha (Complex.I • e i)))
  have hsum (s : Finset (Fin (Module.finrank ℂ B))) :
      ContDiffAt ℝ ∞ (fun q => ∑ i ∈ s, G i q) p := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact contDiffAt_const
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (hG i).add ih
  have eq : (fun q => A q (k q)) = fun q => ∑ i, G i q := by
    funext q
    calc
      A q (k q) = A q (∑ i, e.repr (k q) i • e i) :=
        congrArg (A q) (e.sum_repr (k q)).symm
      _ = ∑ i, G i q := by
        rw [map_sum]
        refine Finset.sum_congr rfl ?_
        intro i _
        rw [scalar_parts (e.repr (k q) i) (e i), map_add (A q),
          map_smul (A q) (e.repr (k q) i).re,
          map_smul (A q) (e.repr (k q) i).im]
  rw [eq]
  exact hsum Finset.univ

theorem smooth_sample_apply (a : X) (R : X → B →ₗ[ℝ] (B × F))
    (hr : ∀ b : B, RegularAt a (sample P.f R a b)) (k : B × F → B)
    (hk : ContDiffAt ℝ ∞ k ((chartAt (B × F) a) a)) :
    ContDiffAt ℝ ∞ (fun q => fieldCoords a (sample P.f R a (k q)) q)
      ((chartAt (B × F) a) a) := by
  let c := chartAt (B × F) a
  let A (q : B × F) : B →ₗ[ℝ] (B × F) :=
    (chartTransport a q).comp ((R (c.symm q)).comp
      ((baseFrame (B := B) (P.f a) (P.f (c.symm q))).restrictScalars ℝ))
  have hA (b : B) : ContDiffAt ℝ ∞ (fun q => A q b) (c a) := hr b
  exact smooth_evaluation A (c a) k hA hk

/-- The J-component in a vertical test is automatically smooth by
SmoothVerticalEnd in Definition 2.1. -/
theorem vRegular_iff (a : X) (U : ∀ x, Fiber P x) :
    VRegular P a U ↔ RegularAt a (verticalField P U) := by
  constructor
  · intro h
    exact h.1
  · intro h
    refine ⟨h, ?_⟩
    apply (regularAt_iff a (verticalField P (turn P U))).mpr
    exact P.smooth_J U a ((regularAt_iff a (verticalField P U)).mp h)

/-- Every vector in the actual tangent kernel extends to a regular
vertical germ. The formula in a fixed chart is v minus the local lift
of Df(q)v. Outside the neighborhood the extension is set to zero. -/
theorem vertical_extension (H : Dolbeault P) (a : X) (v : Fiber P a) :
    ∃ U : ∀ x, Fiber P x, U a = v ∧ VRegular P a U := by
  classical
  obtain ⟨R, T, O, hO, ha, hrep⟩ := H.smooth a
  have splitting (y : X) (hy : y ∈ O) (b : B) :
      baseDifferential P y (R y b) = b :=
    (H.projects y b _ _ (hrep y hy b).1).1
  let c := chartAt (B × F) a
  let v₀ : B × F := v.val
  let w (y : X) : B × F := chartPull ℝ (B × F) a y v₀
  let r (y : X) : B × F := w y - R y (baseDifferential P y (w y))
  have rv (y : X) (hy : y ∈ O) : baseDifferential P y (r y) = 0 := by
    unfold r
    rw [map_sub, splitting y hy, sub_self]
  let U (y : X) : Fiber P y :=
    if hy : y ∈ O then ⟨r y, rv y hy⟩ else 0
  have Uval (y : X) (hy : y ∈ O) :
      verticalField P U y = w y - R y (baseDifferential P y (w y)) := by
    change (U y).val = r y
    simp only [U, dite_eq_left hy]
    rfl
  have hw : w a = v₀ := chartPull_self ℝ (B × F) a v₀
  have hv : baseDifferential P a v₀ = 0 := v.property
  refine ⟨U, ?_, (vRegular_iff P a U).mpr ?_⟩
  · apply Subtype.ext
    change verticalField P U a = v₀
    rw [Uval a ha, hw, hv, map_zero, sub_zero]
  · let k (q : B × F) := fderiv ℝ (baseCoords P a) q v₀
    have hk : ContDiffAt ℝ ∞ k (c a) :=
      (baseCoords_fderiv_smooth P a).clm_apply
        (show ContDiffAt ℝ ∞ (fun _ : B × F => v₀) (c a) from contDiffAt_const)
    have hs : ContDiffAt ℝ ∞
        (fun q => v₀ - fieldCoords a (sample P.f R a (k q)) q) (c a) :=
      (show ContDiffAt ℝ ∞ (fun _ : B × F => v₀) (c a) from contDiffAt_const).sub
        (smooth_sample_apply P a R (fun b => (hrep a ha b).2.1) k hk)
    have hca : a ∈ c.source := mem_chart_source (B × F) a
    have hc := inverseChart_tendsto c hca
    have hnear : ∀ᶠ q in 𝓝 (c a), c.symm q ∈ O :=
      hc.eventually (show ∀ᶠ y in 𝓝 a, y ∈ O from hO.mem_nhds ha)
    unfold RegularAt
    apply hs.congr_of_eventuallyEq
    filter_upwards [c.open_target.mem_nhds (c.map_source hca), hnear,
      near_base_chart P a] with q hq ho ht
    let y := c.symm q
    have hy : y ∈ c.source := c.symm.map_source hq
    have ey : (chartAt (B × F) a) y = q := c.right_inv hq
    have hwq : chartPush ℝ (B × F) a y (w y) = v₀ :=
      chartPush_pull ℝ (B × F) a y hy v₀
    have hd : k q = chartPush ℂ B (P.f a) (P.f y) (baseDifferential P y (w y)) := by
      have h := baseCoords_deriv P a y hy ht (w y)
      change fderiv ℝ (baseCoords P a) ((chartAt (B × F) a) y)
        (chartPush ℝ (B × F) a y (w y)) = _ at h
      rw [ey, hwq] at h
      exact h
    have de : baseDifferential P y (w y) =
        baseFrame (B := B) (P.f a) (P.f y) (k q) := by
      rw [hd]
      exact (chartPull_push ℂ B (P.f a) (P.f y) ht (baseDifferential P y (w y))).symm
    have eq : fieldCoords a (verticalField P U) q =
        v₀ - fieldCoords a (sample P.f R a (k q)) q := by
      change chartPush ℝ (B × F) a y (verticalField P U y) =
        v₀ - chartPush ℝ (B × F) a y (R y (baseFrame (B := B) (P.f a) (P.f y) (k q)))
      rw [Uval y ho, map_sub, hwq, de]
    simp only [eq]

variable (H : Dolbeault P)

/-- Projectability makes the bracket vertical before applying project.
Consequently its value is independent of the pointwise retraction. -/
theorem br_value (a : X) (R : X → B × F) (b : B) (U : ∀ x, Fiber P x)
    (sr : RegularAt a R) (pr : ProjectsTo P a R b)
    (su : RegularAt a (verticalField P U)) :
    inc P a (br P H a R U) = tangentBracket a R (verticalField P U) := by
  let z : Fiber P a := ⟨tangentBracket a R (verticalField P U),
    tangentBracket_vertical P a R b U sr pr su⟩
  exact congrArg (inc P a) (project_inc P H a z)

/-- This is the bracket used in the fiber exterior derivative and Koszul formula. -/
theorem vertical_bracket_value (a : X) (Z U : ∀ x, Fiber P x)
    (hz : VRegular P a Z) (hu : VRegular P a U) :
    inc P a (br P H a (verticalField P Z) U) =
      tangentBracket a (verticalField P Z) (verticalField P U) :=
  br_value P H a (verticalField P Z) 0 U hz.1 (vertical_projects P a Z) hu.1

/-- The bracket appearing in the relative Lie derivative of ω. -/
theorem horizontal_bracket_value (L : X → B →ₗ[ℝ] (B × F))
    (sl : FamilySmooth P.f L) (hl : FixedBar P H L)
    (a : X) (b : B) (U : ∀ x, Fiber P x) (hu : VRegular P a U) :
    inc P a (br P H a (sample P.f L a b) U) =
      tangentBracket a (sample P.f L a b) (verticalField P U) :=
  br_value P H a (sample P.f L a b) b U (sl a b)
    (sample_projects P L (fixedBar_right P H L hl) a b) hu.1

/-- Complex bilinear bracket of R+iT with U+iJU. -/
def barBracket (a : X) (R T : X → B × F) (U : ∀ x, Fiber P x) :
    ComplexTangent B F a :=
  pairAt a
    (tangentBracket a R (verticalField P U) -
      tangentBracket a T (verticalField P (turn P U)))
    (tangentBracket a R (verticalField P (turn P U)) +
      tangentBracket a T (verticalField P U))

/-- Complex bilinear bracket of R-iT with U+iJU. -/
def liftBracket (a : X) (R T : X → B × F) (U : ∀ x, Fiber P x) :
    ComplexTangent B F a :=
  pairAt a
    (tangentBracket a R (verticalField P U) +
      tangentBracket a T (verticalField P (turn P U)))
    (tangentBracket a R (verticalField P (turn P U)) -
      tangentBracket a T (verticalField P U))

private theorem pair_mem_iff (a : X) (v w : Fiber P a) :
    pairAt a (inc P a v) (inc P a w) ∈ P.T01 a ↔ w = P.J a v := by
  change (∃ k : Fiber P a, pairAt a (inc P a v) (inc P a w) =
    vec k.val (P.J a k).val) ↔ _
  constructor
  · rintro ⟨k, hk⟩
    have hv : v = k := Subtype.ext (congrArg vr hk)
    have hw : w = P.J a k := Subtype.ext (congrArg vi hk)
    rw [hv]
    exact hw
  · intro h
    rw [h]
    exact ⟨v, rfl⟩

private theorem bracket_criteria (a : X) (b c : B) (R T : X → B × F)
    (U : ∀ x, Fiber P x) (sr : RegularAt a R) (st : RegularAt a T)
    (pr : ProjectsTo P a R b) (pt : ProjectsTo P a T c) (hu : VRegular P a U) :
    (barBracket P a R T U ∈ P.T01 a ↔
      defect P H a R U + P.J a (defect P H a T U) = 0) ∧
    (liftBracket P a R T U ∈ P.T01 a ↔
      defect P H a R U - P.J a (defect P H a T U) = 0) := by
  have r := br_value P H a R b U sr pr hu.1
  have rj := br_value P H a R b (turn P U) sr pr hu.2
  have t := br_value P H a T c U st pt hu.1
  have tj := br_value P H a T c (turn P U) st pt hu.2
  have ep : defect P H a R U + P.J a (defect P H a T U) =
      br P H a R (turn P U) + br P H a T U -
        P.J a (br P H a R U - br P H a T (turn P U)) := by
    simp only [defect, map_sub, P.square]
    abel
  have em : defect P H a R U - P.J a (defect P H a T U) =
      br P H a R (turn P U) - br P H a T U -
        P.J a (br P H a R U + br P H a T (turn P U)) := by
    simp only [defect, map_sub, map_add, P.square]
    abel
  constructor
  · unfold barBracket
    rw [← r, ← tj, ← rj, ← t, ← map_sub (inc P a), ← map_add (inc P a),
      pair_mem_iff, ep, sub_eq_zero]
  · unfold liftBracket
    rw [← r, ← tj, ← rj, ← t, ← map_add (inc P a), ← map_sub (inc P a),
      pair_mem_iff, em, sub_eq_zero]

/-- A germ representing the lifted antiholomorphic base vector in the
quotient by the vertical (0,1) space. -/
def RepresentsBar (a : X) (b : B) (R T : X → B × F) : Prop :=
  ∃ O : Set X, IsOpen O ∧ a ∈ O ∧ ∀ y ∈ O,
    barClass P y (R y) (T y) = H.op y (baseFrame (B := B) (P.f a) (P.f y) b)

/-- The lifting condition on the Dolbeault operator, using the actual
vertical antiholomorphic tangent distribution. -/
def DolbeaultCondition : Prop :=
  ∀ (a : X) (b : B) (R T : X → B × F), RegularAt a R → RegularAt a T →
    RepresentsBar P H a b R T → ∀ U : ∀ x, Fiber P x,
      VRegular P a U → barBracket P a R T U ∈ P.T01 a

theorem barLifts_iff : BarLifts P H ↔ DolbeaultCondition P H := by
  have step (a : X) (b : B) (R T : X → B × F) (sr : RegularAt a R)
      (st : RegularAt a T) (h : RepresentsBar P H a b R T)
      (U : ∀ x, Fiber P x) (hu : VRegular P a U) :
      barBracket P a R T U ∈ P.T01 a ↔
        defect P H a R U + P.J a (defect P H a T U) = 0 := by
    obtain ⟨O, ho, ha, eq⟩ := h
    have pr : ProjectsTo P a R b := by
      unfold ProjectsTo
      filter_upwards [ho.mem_nhds ha] with y hy
      exact (H.projects y _ _ _ (eq y hy)).1
    have pt : ProjectsTo P a T (Complex.I • b) := by
      unfold ProjectsTo
      filter_upwards [ho.mem_nhds ha] with y hy
      rw [map_smul (baseFrame (B := B) (P.f a) (P.f y))]
      exact (H.projects y _ _ _ (eq y hy)).2
    exact (bracket_criteria P H a b (Complex.I • b) R T U sr st pr pt hu).1
  constructor
  · intro h a b R T sr st hr U hu
    exact (step a b R T sr st hr U hu).mpr (h a b R T sr st hr U hu)
  · intro h a b R T sr st hr U hu
    exact (step a b R T sr st hr U hu).mp (h a b R T sr st hr U hu)

/-- The lifting condition on the (1,0) lift represented by L. -/
def LiftCondition (L : X → B →ₗ[ℝ] (B × F)) : Prop :=
  ∀ (a : X) (b : B) (U : ∀ x, Fiber P x), VRegular P a U →
    liftBracket P a (sample P.f L a b) (sample P.f L a (Complex.I • b)) U ∈ P.T01 a

variable (g : VerticalMetric P)

/-- The metric tests separate every vector in the vertical kernel. -/
theorem pairings_iff (G : Kahler P H g) (a : X) (v : Fiber P a) :
    (∀ W : ∀ x, Fiber P x, VRegular P a W → g a v (W a) = 0) ↔ v = 0 := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨W, hw, sw⟩ := vertical_extension P H a v
    have hz := h W sw
    rw [hw] at hz
    exact (ne_of_gt (G.positive a v hn)) hz
  · intro hv W _
    rw [hv, map_zero]
    rfl

/-- Equivalence of the paired calculation with the geometric lifting
condition, including the converse by extension of arbitrary test values. -/
theorem lifts_iff_geometric (G : Kahler P H g) (L : X → B →ₗ[ℝ] (B × F))
    (sl : FamilySmooth P.f L) (hl : ∀ y b, baseDifferential P y (L y b) = b) :
    Lifts P H g L ↔ LiftCondition P L := by
  have step (a : X) (b : B) (U : ∀ x, Fiber P x) (hu : VRegular P a U) :=
    (bracket_criteria P H a b (Complex.I • b) (sample P.f L a b)
      (sample P.f L a (Complex.I • b)) U (sl a b) (sl a (Complex.I • b))
      (sample_projects P L hl a b) (sample_projects P L hl a (Complex.I • b)) hu).2
  constructor
  · intro h a b U hu
    apply (step a b U hu).mpr
    apply (pairings_iff P H g G a _).mp
    intro W hw
    exact h a b U W hu hw
  · intro h a b U W hu hw
    have he := (step a b U hu).mp (h a b U hu)
    exact (pairings_iff P H g G a _).mpr he W hw

end

end ComplexFiberBundle.Geometry.Twisting.TwistedLifts