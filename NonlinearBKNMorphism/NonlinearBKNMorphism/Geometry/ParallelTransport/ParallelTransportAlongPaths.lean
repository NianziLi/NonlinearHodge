import NonlinearBKNMorphism.Geometry.HolomorphicConnections.PureConnectionExistence
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.ODE.ExistUnique

/-!
Li–Sheng, Nonlinear Riemann-Hilbert correspondence, arXiv:2602.13838v3,
§3.2, Definition 3.10 and (eq:horizontal_ODE).

We use the smooth complex-linear splitting of the holomorphic tangent
sequence and its actual adapted Jacobian frames. The fibration is a
holomorphic submersion, with no requirement that every fiber be inhabited.
Base paths are smooth in the manifold charts on the entire base.

The endpoint construction is an input to the parent Theorem 3.21.
Existence for complete connections, homotopy invariance and holomorphicity
of transport remain separate geometric steps.
-/

namespace NzLean.HolomorphicConnections.Definition310

noncomputable section

open TopologicalSpace Filter CategoryTheory Set
open NonlinearHodge
open NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.AdaptedFrames
open NonlinearHodge.PaperGeometry.AdaptedFrames.Atlas
open CoverDolbeault SplittingCochains
open scoped Manifold ContDiff Topology NNReal

universe u

def timeInterval : Set ℝ := Set.Icc 0 1

section

variable {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Real differentiation of the complex coordinates, including the
one-sided velocities at the two endpoints. -/
def velocity (p : ℝ → F) : ℝ → F := derivWithin p timeInterval

/-- Smoothness in coordinates means differentiability of every successive
within derivative. Representatives outside the interval are immaterial. -/
def SmoothInChart (p : ℝ → F) (t : ℝ) : Prop :=
  ∀ n : ℕ, DifferentiableWithinAt ℝ
    ((velocity (F := F))^[n] p) timeInterval t

theorem hasVelocity {p : ℝ → F} {t : ℝ} (h : SmoothInChart p t) :
    HasDerivWithinAt p (velocity p t) timeInterval t := by
  have h0 : DifferentiableWithinAt ℝ p timeInterval t := h 0
  exact h0.hasDerivWithinAt

theorem continuousVelocity {p : ℝ → F} {t : ℝ} (h : SmoothInChart p t) :
    ContinuousWithinAt (velocity p) timeInterval t := by
  have h1 : DifferentiableWithinAt ℝ (velocity p) timeInterval t := h 1
  exact h1.continuousWithinAt

/-- Restriction to the right-hand germ used in ODE uniqueness. -/
theorem rightDerivative {p : ℝ → F} {v : F} {t : ℝ}
    (h : HasDerivWithinAt p v timeInterval t)
    (ht : t ∈ Set.Ico (0 : ℝ) 1) :
    HasDerivWithinAt p v (Set.Ici t) t := by
  have hs : Set.Ici t ∩ Set.Iio (1 : ℝ) ⊆ timeInterval := by
    intro s hst
    exact ⟨ht.1.trans hst.1, le_of_lt hst.2⟩
  have hn : 𝓝[Set.Ici t ∩ Set.Iio (1 : ℝ)] t = 𝓝[Set.Ici t] t :=
    (nhdsWithin_restrict' _ (Iio_mem_nhds ht.2)).symm
  simpa only [HasDerivWithinAt, HasFDerivWithinAt, hn] using (h.mono hs)

end

/-- A smooth base path on the closed unit interval. The chart family is
that of S itself. In particular the chart centered at the current base
point is available even when that point has an empty fiber. -/
structure BasePath (B S : Type u) [NormedAddCommGroup B] [NormedSpace ℝ B]
    [TopologicalSpace S] [ChartedSpace B S] where
  curve : ℝ → S
  continuous : ContinuousOn curve timeInterval
  smooth : ∀ t ∈ timeInterval, ∀ s : S, curve t ∈ (chartAt B s).source →
    SmoothInChart (fun r => chartAt B s (curve r)) t

/-- A relative neighborhood of a time strictly before b contains a
nondegenerate closed segment extending towards b. -/
theorem shortInterval {a b : ℝ} {Q : ℝ → Prop}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (hQ : ∀ᶠ t in 𝓝[timeInterval] a, Q t) :
    ∃ z : ℝ, a < z ∧ z ≤ b ∧
      ∀ t ∈ Set.Icc a z, t ∈ timeInterval ∧ Q t := by
  have hmem : {t | Q t} ∈ 𝓝[timeInterval] a := hQ
  obtain ⟨ε, he, hs⟩ := Metric.mem_nhdsWithin_iff.mp hmem
  obtain ⟨z, haz, hz⟩ := exists_between (lt_min hab (lt_add_of_pos_right a he))
  have hzb : z ≤ b := hz.le.trans (min_le_left _ _)
  have hze : z < a + ε := lt_of_lt_of_le hz (min_le_right _ _)
  refine ⟨z, haz, hzb, ?_⟩
  intro t ht
  have hI : t ∈ timeInterval := ⟨ha.trans ht.1, ht.2.trans (hzb.trans hb)⟩
  refine ⟨hI, hs ⟨?_, hI⟩⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1),
    sub_lt_iff_lt_add, add_comm ε a]
  exact lt_of_le_of_lt ht.2 hze

/-- The Hausdorff hypothesis makes the set of coincidence times closed.
Its maximum on each initial interval must be its right endpoint. -/
theorem eqOn_of_forward {M : Type u} [TopologicalSpace M] [T2Space M]
    {p q : ℝ → M} (hp : ContinuousOn p timeInterval)
    (hq : ContinuousOn q timeInterval) (h0 : p 0 = q 0)
    (step : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → p a = q a →
      ∃ z : ℝ, a < z ∧ z ≤ b ∧ p z = q z) :
    Set.EqOn p q timeInterval := by
  intro b hb
  have sub : Set.Icc (0 : ℝ) b ⊆ timeInterval := by
    intro t ht
    exact ⟨ht.1, ht.2.trans hb.2⟩
  have pc : Continuous (fun t : Set.Icc (0 : ℝ) b => p t.val) :=
    continuousOn_iff_continuous_domRestrict.mp (hp.mono sub)
  have qc : Continuous (fun t : Set.Icc (0 : ℝ) b => q t.val) :=
    continuousOn_iff_continuous_domRestrict.mp (hq.mono sub)
  let Y := {t : Set.Icc (0 : ℝ) b | p t.val = q t.val}
  let _ : CompactSpace (Set.Icc (0 : ℝ) b) :=
    isCompact_iff_compactSpace.mp isCompact_Icc
  have hY : IsCompact Y := (isClosed_eq pc qc).isCompact
  have hne : Y.Nonempty := ⟨⟨0, le_rfl, hb.1⟩, h0⟩
  obtain ⟨a, ha, hmax⟩ := hY.exists_isMaxOn hne
    (show ContinuousOn (fun t : Set.Icc (0 : ℝ) b => t.val) Y from
      continuous_subtype_val.continuousOn)
  have he : p a.val = q a.val := ha
  rcases lt_or_eq_of_le a.property.2 with hab | hab
  · obtain ⟨z, haz, hzb, hz⟩ := step a.val b a.property.1 hab hb.2 he
    have hzY : (⟨z, a.property.1.trans haz.le, hzb⟩ : Set.Icc (0 : ℝ) b) ∈ Y := hz
    have hza : z ≤ a.val := hmax hzY
    exact (not_le_of_gt haz hza).elim
  · rw [hab] at he
    exact he

section

variable {D W : Type u}
  [NormedAddCommGroup D] [NormedSpace ℂ D]
  [NormedAddCommGroup W] [NormedSpace ℂ W]

/-- Evaluation on a bounded base velocity turns a Lipschitz family of
linear operators into a uniformly Lipschitz family of vector fields. -/
theorem evaluation_lipschitz {M : W → D →L[ℂ] W} {T : Set W}
    {K R : ℝ≥0} (hM : LipschitzOnWith K M T)
    (v : D) (hv : ‖v‖ ≤ (R : ℝ)) :
    LipschitzOnWith (K * R) (fun y => M y v) T := by
  refine lipschitzOnWith_iff_norm_sub_le.mpr ?_
  intro x hx y hy
  have hxy : ‖M x - M y‖ ≤ (K : ℝ) * ‖x - y‖ := hM.norm_sub_le hx hy
  change ‖(M x - M y) v‖ ≤ ((K * R : ℝ≥0) : ℝ) * ‖x - y‖
  calc
    ‖(M x - M y) v‖ ≤ ‖M x - M y‖ * ‖v‖ :=
      (M x - M y).le_opNorm v
    _ ≤ ((K : ℝ) * ‖x - y‖) * (R : ℝ) :=
      mul_le_mul hxy hv (norm_nonneg _) ((norm_nonneg _).trans hxy)
    _ = _ := by rw [NNReal.coe_mul, mul_right_comm]

/-- Local uniqueness for the chart equation y' = M(y)w(t). The predicate
G records the common chart domain of the two curves. -/
theorem matrixComparison
    [NormedSpace ℝ W] [NormedSpace ℝ (D →L[ℂ] W)] [FiniteDimensional ℂ W]
    {M : W → D →L[ℂ] W} {w : ℝ → D} {p q : ℝ → W}
    {G : ℝ → Prop} {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) (he : p a = q a)
    (hM : ContDiffAt ℝ ∞ M (p a))
    (hw : ContinuousWithinAt w timeInterval a)
    (hp : ContinuousWithinAt p timeInterval a)
    (hq : ContinuousWithinAt q timeInterval a)
    (hG : ∀ᶠ t in 𝓝[timeInterval] a, G t)
    (hp' : ∀ t ∈ timeInterval, G t →
      HasDerivWithinAt p (M (p t) (w t)) timeInterval t)
    (hq' : ∀ t ∈ timeInterval, G t →
      HasDerivWithinAt q (M (q t) (w t)) timeInterval t) :
    ∃ z : ℝ, a < z ∧ z ≤ b ∧ G z ∧ p z = q z := by
  let _ : CompleteSpace W := FiniteDimensional.completeSpace ℂ W
  have h1 : ContDiffAt ℝ 1 M (p a) := hM.of_le (by simp)
  obtain ⟨K, T, hT, hL⟩ := h1.exists_lipschitzOnWith
  let R : ℝ≥0 := ⟨‖w a‖ + 1, add_nonneg (norm_nonneg _) zero_le_one⟩
  have hR : ‖w a‖ < (R : ℝ) := lt_add_of_pos_right _ zero_lt_one
  have hbd : ∀ᶠ t in 𝓝[timeInterval] a, ‖w t‖ < (R : ℝ) :=
    hw.norm (Iio_mem_nhds hR)
  have hTq : T ∈ 𝓝 (q a) := by
    rw [← he]
    exact hT
  have hpT : ∀ᶠ t in 𝓝[timeInterval] a, p t ∈ T := hp hT
  have hqT : ∀ᶠ t in 𝓝[timeInterval] a, q t ∈ T := hq hTq
  have localData : ∀ᶠ t in 𝓝[timeInterval] a,
      G t ∧ p t ∈ T ∧ q t ∈ T ∧ ‖w t‖ ≤ (R : ℝ) := by
    filter_upwards [hG, hpT, hqT, hbd] with t ht hpt hqt hwt
    exact ⟨ht, hpt, hqt, hwt.le⟩
  obtain ⟨z, haz, hzb, hs⟩ := shortInterval ha hab hb localData
  let v : ℝ → W → W := fun t y => M y (w t)
  have lip : ∀ t ∈ Set.Ico a z, LipschitzOnWith (K * R) (v t) T := by
    intro t ht
    exact evaluation_lipschitz hL (w t) (hs t ⟨ht.1, ht.2.le⟩).2.2.2.2
  have reg (r : ℝ → W)
      (hr : ∀ t ∈ timeInterval, G t →
        HasDerivWithinAt r (v t (r t)) timeInterval t) :
      ContinuousOn r (Set.Icc a z) ∧
        ∀ t ∈ Set.Ico a z, HasDerivWithinAt r (v t (r t)) (Set.Ici t) t := by
    constructor
    · intro t ht
      have hd := hr t (hs t ht).1 (hs t ht).2.1
      apply hd.continuousWithinAt.mono
      intro s hst
      exact (hs s hst).1
    · intro t ht
      have ht' := hs t ⟨ht.1, ht.2.le⟩
      exact rightDerivative (hr t ht'.1 ht'.2.1)
        ⟨ha.trans ht.1, lt_of_lt_of_le ht.2 (hzb.trans hb)⟩
  have rp := reg p hp'
  have rq := reg q hq'
  have eq : Set.EqOn p q (Set.Icc a z) :=
    ODE_solution_unique_of_mem_Icc_right (v := v) (s := fun _ => T)
      lip rp.1 rp.2 (fun t ht => (hs t ⟨ht.1, ht.2.le⟩).2.2.1)
      rq.1 rq.2 (fun t ht => (hs t ⟨ht.1, ht.2.le⟩).2.2.2.1) he
  have hz : z ∈ Set.Icc a z := ⟨haz.le, le_rfl⟩
  exact ⟨z, haz, hzb, (hs z hz).2.1, eq hz⟩

end

/-- A holomorphic fibration presented by the project's adapted atlas.
The atlas supplies product coordinates at every point of X. Its base
charts need only cover the image of f. -/
structure AdaptedFibration (E B V : Type u)
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {X S ι : Type u}
    [TopologicalSpace X] [T2Space X] [ChartedSpace E X]
    [IsManifold 𝓘(ℂ,E) 1 X]
    [TopologicalSpace S] [T2Space S] [ChartedSpace B S]
    [IsManifold 𝓘(ℂ,B) 1 S]
    (f : X → S) (U : OpenCover X ι) where
  atlas : AdaptedFrames.Atlas (E := E) (B := B) f U V

variable {X S E B V ι : Type u}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [TopologicalSpace X] [T2Space X] [ChartedSpace E X]
  [IsManifold 𝓘(ℂ,E) 1 X]
  [TopologicalSpace S] [T2Space S] [ChartedSpace B S]
  [IsManifold 𝓘(ℂ,B) 1 S]
  {f : X → S} {U : OpenCover X ι}

/-- The standard splitting in an adapted chart proves surjectivity of
the differential at every point of the total space. -/
theorem holomorphicSubmersion (P : AdaptedFibration E B V f U) :
    ∀ x : X, MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,B) f x ∧
      Function.Surjective (TangentSequence.projection (E := E) (B := B) f x) := by
  intro x
  obtain ⟨i, hi⟩ := U.covers x
  let L := P.atlas.standardSplitting i ⟨x, hi⟩
  refine ⟨P.atlas.holomorphic x, ?_⟩
  intro b
  exact ⟨L.val b, L.property b⟩

/-- Only points of the image are needed for the adapted base charts. -/
theorem baseCharts_cover_image (P : AdaptedFibration E B V f U) (s : S)
    (hs : s ∈ Set.range f) :
    ∃ (i : ι) (x : U.U i), f x.val = s ∧ s ∈ (P.atlas.base i).source := by
  obtain ⟨y, rfl⟩ := hs
  obtain ⟨i, hi⟩ := U.covers y
  exact ⟨i, ⟨y, hi⟩, rfl, P.atlas.inBase i ⟨y, hi⟩⟩

variable [NormedSpace ℝ B] [IsScalarTower ℝ ℂ B]
  [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]

/-- Smooth total-space paths in the adapted product coordinates. -/
structure TotalPath (P : AdaptedFibration E B V f U) where
  curve : ℝ → X
  continuous : ContinuousOn curve timeInterval
  smooth : ∀ t ∈ timeInterval, ∀ i : ι, curve t ∈ U.U i →
    SmoothInChart (fun r => P.atlas.chart i (curve r)) t

variable (P : AdaptedFibration E B V f U)

def baseCoord (γ : BasePath B S) (i : ι) : ℝ → B :=
  fun t => P.atlas.base i (γ.curve t)

def totalCoord (c : TotalPath P) (i : ι) : ℝ → B × V :=
  fun t => P.atlas.chart i (c.curve t)

variable (A : SmoothConnection (E := E) (B := B) (f := f) P.atlas.smoothHomForms)

/-- Definition 3.10. In holomorphic coordinates the real time derivative
has exactly the coefficients of the (1,0) velocity. The inverse complex
Jacobians return the tangent representatives to which the splitting applies. -/
def IsHorizontalLift (γ : BasePath B S) (c : TotalPath P) : Prop :=
  ∀ t ∈ timeInterval, f (c.curve t) = γ.curve t ∧
    ∀ (i : ι) (hi : c.curve t ∈ U.U i),
      let x : U.U i := ⟨c.curve t, hi⟩
      (P.atlas.totalD i x).symm (velocity (totalCoord P c i) t) =
        (A.lift x.val).val ((P.atlas.baseD i x).symm (velocity (baseCoord P γ i) t))

/-- The ambient Hom matrix of the global smooth splitting. -/
def liftMatrix (i : ι) : B × V → B →L[ℂ] B × V :=
  P.atlas.ambientMatrix (⊤ : Opens X) (fun y => (A.lift y.val).val) i

/-- SmoothHomOn gives real smoothness of the full operator-valued matrix
at every point of the adapted chart, including its vertical block. -/
theorem liftMatrix_smooth (i : ι) (x : U.U i) :
    ContDiffAt ℝ ∞ (liftMatrix P A i) (P.atlas.chart i x.val) := by
  have H : P.atlas.SmoothHomOn (⊤ : Opens X) (fun y => (A.lift y.val).val) := by
    rcases A with ⟨L, hL⟩
    exact hL
  exact H i ⟨x.val, Set.mem_univ _⟩ x.property

/-- Evaluating the ambient matrix at a chart point conjugates the
splitting by the actual total and base coordinate differentials. -/
theorem liftMatrix_apply (i : ι) (x : U.U i) (b : B) :
    liftMatrix P A i (P.atlas.chart i x.val) b =
      P.atlas.totalD i x ((A.lift x.val).val ((P.atlas.baseD i x).symm b)) := by
  classical
  have hs : x.val ∈ (P.atlas.chart i).source :=
    (P.atlas.source i).symm ▸ x.property
  have hinv : (P.atlas.chart i).symm (P.atlas.chart i x.val) = x.val :=
    (P.atlas.chart i).left_inv hs
  have hmem : (P.atlas.chart i).symm (P.atlas.chart i x.val) ∈ (⊤ : Opens X) ∧
      (P.atlas.chart i).symm (P.atlas.chart i x.val) ∈ U.U i := by
    rw [hinv]
    exact ⟨Set.mem_univ _, x.property⟩
  let y : U.U i := ⟨(P.atlas.chart i).symm (P.atlas.chart i x.val), hmem.2⟩
  have hy : y = x := Subtype.ext hinv
  have e := congrArg (fun z : U.U i => P.atlas.totalD i z
    ((A.lift z.val).val ((P.atlas.baseD i z).symm b))) hy
  simp only [liftMatrix, AdaptedFrames.Atlas.ambientMatrix, dite_eq_left hmem]
  exact e

/-- The entries of this complex-linear map are Γ_i^α in the paper. -/
def coefficient (i : ι) (x : U.U i) : B →L[ℂ] V :=
  (ContinuousLinearMap.snd ℂ B V).comp
    (liftMatrix P A i (P.atlas.chart i x.val))

theorem matrix_graph (i : ι) (x : U.U i) (b : B) :
    liftMatrix P A i (P.atlas.chart i x.val) b =
      (b, coefficient P A i x b) := by
  apply Prod.ext
  · rw [liftMatrix_apply P A i x b]
    erw [P.atlas.base_block, (A.lift x.val).property,
      ContinuousLinearEquiv.apply_symm_apply]
  · rfl

theorem velocity_iff_matrix (i : ι) (x : U.U i) (b : B) (w : B × V) :
    (P.atlas.totalD i x).symm w =
      (A.lift x.val).val ((P.atlas.baseD i x).symm b) ↔
    w = liftMatrix P A i (P.atlas.chart i x.val) b := by
  rw [liftMatrix_apply P A i x b]
  constructor
  · intro h
    exact ((P.atlas.totalD i x).apply_symm_apply w).symm.trans
      (congrArg (P.atlas.totalD i x) h)
  · intro h
    exact (congrArg (P.atlas.totalD i x).symm h).trans
      ((P.atlas.totalD i x).symm_apply_apply _)

/-- For a velocity expressed as (ds,dz), horizontality is precisely
the positive-sign vertical equation dz = Γ(ds). -/
theorem horizontalVector_iff_ode (i : ι) (x : U.U i) (w : B × V) :
    (P.atlas.totalD i x).symm w =
      (A.lift x.val).val ((P.atlas.baseD i x).symm w.1) ↔
    w.2 = coefficient P A i x w.1 := by
  rw [velocity_iff_matrix P A i x w.1 w, matrix_graph P A i x w.1]
  constructor
  · intro h
    have hsnd := congrArg (@Prod.snd B V) h
    exact hsnd
  · intro h
    exact Prod.ext rfl h

/-- The coordinate form of the horizontal lift. The first component is
the prescribed base velocity and the second is (eq:horizontal_ODE).
Evaluation of Γ contracts the base coordinate index. -/
theorem isHorizontalLift_iff_coordinates (γ : BasePath B S) (c : TotalPath P) :
    IsHorizontalLift P A γ c ↔
      ∀ t ∈ timeInterval, f (c.curve t) = γ.curve t ∧
        ∀ (i : ι) (hi : c.curve t ∈ U.U i),
          let x : U.U i := ⟨c.curve t, hi⟩
          let ds := velocity (baseCoord P γ i) t
          let dw := velocity (totalCoord P c i) t
          dw.1 = ds ∧ dw.2 = coefficient P A i x ds := by
  constructor
  · intro h t ht
    refine ⟨(h t ht).1, ?_⟩
    intro i hi
    let x : U.U i := ⟨c.curve t, hi⟩
    have e := (velocity_iff_matrix P A i x (velocity (baseCoord P γ i) t)
      (velocity (totalCoord P c i) t)).mp ((h t ht).2 i hi)
    have eq := e.trans (matrix_graph P A i x _)
    have hfst := congrArg (@Prod.fst B V) eq
    have hsnd := congrArg (@Prod.snd B V) eq
    exact ⟨hfst, hsnd⟩
  · intro h t ht
    refine ⟨(h t ht).1, ?_⟩
    intro i hi
    let x : U.U i := ⟨c.curve t, hi⟩
    have e := (h t ht).2 i hi
    apply (velocity_iff_matrix P A i x (velocity (baseCoord P γ i) t)
      (velocity (totalCoord P c i) t)).mpr
    rw [matrix_graph P A i x]
    exact Prod.ext e.1 e.2

/-- A horizontal path solves the chart ODE with the actual derivative of
its product coordinates. -/
theorem chartEquation (γ : BasePath B S) (c : TotalPath P)
    (hc : IsHorizontalLift P A γ c) (i : ι) (t : ℝ)
    (ht : t ∈ timeInterval) (hi : c.curve t ∈ U.U i) :
    HasDerivWithinAt (totalCoord P c i)
      (liftMatrix P A i (totalCoord P c i t) (velocity (baseCoord P γ i) t))
      timeInterval t := by
  have eq : velocity (totalCoord P c i) t =
      liftMatrix P A i (totalCoord P c i t) (velocity (baseCoord P γ i) t) :=
    (velocity_iff_matrix P A i ⟨c.curve t, hi⟩ (velocity (baseCoord P γ i) t)
      (velocity (totalCoord P c i) t)).mp ((hc t ht).2 i hi)
  rw [← eq]
  exact hasVelocity (c.smooth t ht i hi)

/-- At any meeting time before b, both lifts enter one adapted chart.
The first component of the smooth lifted velocity supplies a continuous
representative of the common base velocity on this chart. This argument
uses only points reached by the lifts. -/
theorem lift_forward (γ : BasePath B S) (c d : TotalPath P)
    (hc : IsHorizontalLift P A γ c) (hd : IsHorizontalLift P A γ d)
    (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (he : c.curve a = d.curve a) :
    ∃ z : ℝ, a < z ∧ z ≤ b ∧ c.curve z = d.curve z := by
  have haI : a ∈ timeInterval := ⟨ha, hab.le.trans hb⟩
  obtain ⟨i, hi⟩ := U.covers (c.curve a)
  have hj : d.curve a ∈ U.U i := by
    rw [← he]
    exact hi
  let G : ℝ → Prop := fun t => c.curve t ∈ U.U i ∧ d.curve t ∈ U.U i
  have hci : ∀ᶠ t in 𝓝[timeInterval] a, c.curve t ∈ U.U i :=
    (c.continuous a haI) ((U.U i).isOpen.mem_nhds hi)
  have hdi : ∀ᶠ t in 𝓝[timeInterval] a, d.curve t ∈ U.U i :=
    (d.continuous a haI) ((U.U i).isOpen.mem_nhds hj)
  have e : totalCoord P c i a = totalCoord P d i a :=
    congrArg (P.atlas.chart i) he
  let w : ℝ → B := fun t => (velocity (totalCoord P c i) t).1
  have hv : ContinuousWithinAt (velocity (totalCoord P c i)) timeInterval a :=
    continuousVelocity (c.smooth a haI i hi)
  have hw : ContinuousWithinAt w timeInterval a := by
    have hfst : ContinuousAt (@Prod.fst B V) (velocity (totalCoord P c i) a) :=
      continuous_fst.continuousAt
    exact Filter.Tendsto.comp hfst hv
  have hds (t : ℝ) (ht : t ∈ timeInterval) (hg : G t) :
      w t = velocity (baseCoord P γ i) t :=
    (((isHorizontalLift_iff_coordinates P A γ c).mp hc t ht).2 i hg.1).1
  obtain ⟨z, haz, hzb, hz, eq⟩ := matrixComparison
    (M := liftMatrix P A i) (w := w)
    (p := totalCoord P c i) (q := totalCoord P d i) (G := G)
    ha hab hb e (liftMatrix_smooth P A i ⟨c.curve a, hi⟩) hw
    (hasVelocity (c.smooth a haI i hi)).continuousWithinAt
    (hasVelocity (d.smooth a haI i hj)).continuousWithinAt
    (hci.and hdi)
    (fun t ht hg => by
      rw [hds t ht hg]
      exact chartEquation P A γ c hc i t ht hg.1)
    (fun t ht hg => by
      rw [hds t ht hg]
      exact chartEquation P A γ d hd i t ht hg.2)
  refine ⟨z, haz, hzb, ?_⟩
  have hcs : c.curve z ∈ (P.atlas.chart i).source :=
    (P.atlas.source i).symm ▸ hz.1
  have hds' : d.curve z ∈ (P.atlas.chart i).source :=
    (P.atlas.source i).symm ▸ hz.2
  exact ((P.atlas.chart i).left_inv hcs).symm.trans
    ((congrArg (P.atlas.chart i).symm eq).trans ((P.atlas.chart i).left_inv hds'))

variable (γ : BasePath B S)

/-- A solution defined on the entire unit interval with the given initial
point in the fiber of γ(0). -/
def LiftsFrom (x : {x : X // f x = γ.curve 0}) (c : TotalPath P) : Prop :=
  c.curve 0 = x.val ∧ IsHorizontalLift P A γ c

/-- Uniqueness follows from the smooth connection and the Hausdorff
manifold structure. Equality is restricted to the prescribed time interval. -/
theorem lift_unique (x : {x : X // f x = γ.curve 0}) (c d : TotalPath P)
    (hc : LiftsFrom P A γ x c) (hd : LiftsFrom P A γ x d) :
    Set.EqOn c.curve d.curve timeInterval :=
  eqOn_of_forward c.continuous d.continuous (hc.1.trans hd.1.symm)
    (lift_forward P A γ c d hc.2 hd.2)

/-- The defining property of parallel transport in Definition 3.10. -/
def IsParallelTransport
    (τ : {x : X // f x = γ.curve 0} → {y : X // f y = γ.curve 1}) : Prop :=
  ∀ x, ∃ c : TotalPath P, LiftsFrom P A γ x c ∧
    (∀ d : TotalPath P, LiftsFrom P A γ x d →
      Set.EqOn d.curve c.curve timeInterval) ∧
    (τ x).val = c.curve 1

/-- Transport at an individual initial point whenever its solution exists
throughout the unit interval. -/
def parallelTransportAt (x : {x : X // f x = γ.curve 0})
    (hs : ∃ c : TotalPath P, LiftsFrom P A γ x c) :
    {y : X // f y = γ.curve 1} := by
  let c := Classical.choose hs
  have hc : LiftsFrom P A γ x c := Classical.choose_spec hs
  exact ⟨c.curve 1, (hc.2 1 ⟨zero_le_one, le_rfl⟩).1⟩

/-- The endpoint is independent of the selected solution. -/
theorem parallelTransportAt_eq (x : {x : X // f x = γ.curve 0})
    (hs : ∃ c : TotalPath P, LiftsFrom P A γ x c)
    (c : TotalPath P) (hc : LiftsFrom P A γ x c) :
    (parallelTransportAt P A γ x hs).val = c.curve 1 := by
  have h1 : (1 : ℝ) ∈ timeInterval := ⟨zero_le_one, le_rfl⟩
  exact lift_unique P A γ x (Classical.choose hs) c (Classical.choose_spec hs) hc h1

/-- Li–Sheng, Definition 3.10. Parallel transport along γ sends each
initial point to the endpoint of its unique horizontal lift. The existence
condition concerns this particular path. Empty initial fibers are allowed,
and completeness on other paths is unnecessary. -/
def parallelTransportAlong
    (sol : ∀ x : {x : X // f x = γ.curve 0},
      ∃ c : TotalPath P, LiftsFrom P A γ x c) :
    {x : X // f x = γ.curve 0} → {y : X // f y = γ.curve 1} :=
  fun x => parallelTransportAt P A γ x (sol x)

variable (sol : ∀ x : {x : X // f x = γ.curve 0},
  ∃ c : TotalPath P, LiftsFrom P A γ x c)

/-- Existence alone suffices for the constructed map to satisfy the
unique-horizontal-lift definition of transport. -/
theorem parallelTransportAlong_spec :
    IsParallelTransport P A γ (parallelTransportAlong P A γ sol) := by
  intro x
  obtain ⟨c, hc⟩ := sol x
  refine ⟨c, hc, ?_, ?_⟩
  · intro d hd
    exact lift_unique P A γ x d c hd hc
  · exact parallelTransportAt_eq P A γ x (sol x) c hc

theorem isParallelTransport_iff
    (τ : {x : X // f x = γ.curve 0} → {y : X // f y = γ.curve 1}) :
    IsParallelTransport P A γ τ ↔ τ = parallelTransportAlong P A γ sol := by
  constructor
  · intro hτ
    funext x
    apply Subtype.ext
    obtain ⟨c, hc, _, he⟩ := hτ x
    exact he.trans (parallelTransportAt_eq P A γ x (sol x) c hc).symm
  · rintro rfl
    exact parallelTransportAlong_spec P A γ sol

end

end NzLean.HolomorphicConnections.Definition310
