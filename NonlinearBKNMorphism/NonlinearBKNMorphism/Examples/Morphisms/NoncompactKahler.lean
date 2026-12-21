import NonlinearBKNMorphism.Geometry.Graphs.InducedAtlas
import NonlinearBKNMorphism.Examples.Morphisms.NoncompactMorphism

/-!
# The metric connection and closed form of Example 6.13

The coordinate formulas now give global structures on the original
noncompact quotient. Smoothness of the projector is tested in the
tangent-bundle atlas. Smoothness and closedness of the two-form are
checked on all smooth plots.
-/

noncomputable section
namespace NonlinearBKNMorphism.GraphDegree.Noncompact

open Complex Filter Sections Subfibrations
open scoped Topology Manifold ContDiff NonlinearBKNMorphism.Subexamples.Conic.Elliptic

variable (q : ℝ) (h₀ : 0 < q) (h₁ : q < 1)

local notation "R" => 𝓘(ℝ, ℂ × ℂ)
local notation "X" => Source q h₀ h₁
local notation "TX" => TangentBundle R X

/-- The metric horizontal lift in the preferred tangent coordinates. -/
def liftMetric (x : X) : ℂ →ₗ[ℝ] ℂ × ℂ :=
  (Metric.horizontal_linear q (chartAt (ℂ × ℂ) x x)).mk' _

theorem liftMetric_chart (a : ℂ) (x : X) (hx : x ∈ (chart q h₀ h₁ a).source) (v : ℂ) :
    mfderiv R R (chart q h₀ h₁ a) x (liftMetric q h₀ h₁ x v) =
      Metric.horizontal q (chart q h₀ h₁ a x) v := by
  obtain ⟨m,n,he,hd⟩ := frame_shift q h₀ h₁ a x hx
  rw [he]
  exact (DFunLike.congr_fun hd _).trans (Metric.shift_lifts q m n (chartAt (ℂ × ℂ) x x) v).1

private def metricProjector (p : TX) : TX :=
  let v : ℂ × ℂ := p.2
  ⟨p.1, v - liftMetric q h₀ h₁ p.1 v.1⟩

private theorem metricProjector_smooth :
    ContMDiff ((R).prod R) ((R).prod R) ∞ (metricProjector q h₀ h₁) := by
  intro p
  let e := trivializationAt (ℂ × ℂ) (TangentSpace R) p.1
  let c := chartAt (ℂ × ℂ) p.1
  have hid : ContMDiffAt ((R).prod R) ((R).prod R) ∞ (id : TX → TX) p := contMDiffAt_id
  obtain ⟨hπ,hv⟩ := Bundle.contMDiffAt_totalSpace_iff.mp hid
  have ha : ContMDiffAt ((R).prod R) R ∞ (fun t : TX => c t.1) p :=
    ((contMDiffOn_chart (I := R) (x := p.1) (n := ∞)).contMDiffAt
      (c.open_source.mem_nhds (mem_chart_source _ _))).comp p hπ
  have hb : ContMDiffAt ((R).prod R) 𝓘(ℝ,ℂ) ∞ (fun t : TX => (e t).2.1) p :=
    (ContinuousLinearMap.fst ℝ ℂ ℂ).contDiff.contMDiff.contMDiffAt.comp p hv
  have hc : ContMDiffAt ((R).prod R) R ∞
      (fun t : TX => Metric.horizontal q (c t.1) (e t).2.1) p :=
    (Metric.horizontal_smooth q).contMDiff.contMDiffAt.comp p (ha.prodMk_space hb)
  refine Bundle.contMDiffAt_totalSpace_iff.mpr ⟨hπ,?_⟩
  apply (hv.sub hc).congr_of_eventuallyEq
  filter_upwards [hπ.continuousAt.eventually (c.open_source.eventually_mem
    (mem_chart_source _ _))] with t ht
  have eq (u : TX) (hu : u.1 = t.1) :
      (e u).2 = mfderiv R R c u.1 u.2 := by
    have hh : MDifferentiableAt R R c u.1 :=
      ((contMDiffOn_chart (I := R) (x := p.1) (n := ∞)).contMDiffAt
        (c.open_source.mem_nhds (hu.symm ▸ ht))).mdifferentiableAt (by simp)
    unfold e
    rw [TangentBundle.trivializationAt_apply, mfderiv, ite_eq_left hh]
    rfl
  let a := center (projection q h₀ h₁ p.1)
  obtain ⟨m,hm⟩ := chart_derivative q h₀ h₁ a t.1 ht
  let v : ℂ × ℂ := t.2
  have he' : (e t).2 = (v.1,(q : ℂ) ^ m * v.2) := (eq t rfl).trans (hm v)
  have hv₁ : (e t).2.1 = v.1 := by rw [he']
  change (e (metricProjector q h₀ h₁ t)).2 = (e t).2 - Metric.horizontal q (c t.1) (e t).2.1
  rw [hv₁]
  have hl : (show ℂ × ℂ →L[ℝ] ℂ × ℂ from mfderiv R R c t.1) (liftMetric q h₀ h₁ t.1 v.1) =
      Metric.horizontal q (c t.1) v.1 := liftMetric_chart q h₀ h₁ a t.1 ht v.1
  exact (eq (metricProjector q h₀ h₁ t) rfl).trans
    ((map_sub (show ℂ × ℂ →L[ℝ] ℂ × ℂ from mfderiv R R c t.1) v _).trans
      (congrArg₂ (· - ·) (eq t rfl).symm hl))

def metricConnection : RealConnection ℂ ℂ (projection q h₀ h₁) where
  smoothProjection := projection_smooth q h₀ h₁ ℝ
  lift x := liftMetric q h₀ h₁ x
  right x b := projection_derivative q h₀ h₁ ℝ x (liftMetric q h₀ h₁ x b)
  smooth := by
    convert metricProjector_smooth q h₀ h₁ using 1
    funext p
    let v : ℂ × ℂ := p.2
    exact congrArg (fun b => (⟨p.1, v - liftMetric q h₀ h₁ p.1 b⟩ : TX))
      (projection_derivative q h₀ h₁ ℝ p.1 v)

/-- The Kähler horizontal lift is characterized by orthogonality to all
vertical vectors under the descended total form. -/
theorem kernel_iff (x : X) (v : ℂ × ℂ) :
    (∀ w : ℂ, totalForm q h₀ h₁ x ![v,(0,w)] = 0) ↔
      v = (metricConnection q h₀ h₁).lift x v.1 :=
  Metric.horizontal_iff _ _ _

/-- The Higgs and metric-conjugate corrections give precisely the flat
connection already defined using the flat atlas. -/
theorem total_lift (x : X) (v : ℂ) :
    (show ℂ × ℂ from (metricConnection q h₀ h₁).lift x v) + higgs q h₀ h₁ x v +
      (0,Metric.U q v (chartAt (ℂ × ℂ) x x)) =
        (show ℂ × ℂ from (connection q h₀ h₁).lift x v) := by
  rw [horizontal_eq_flatLift]
  let p := chartAt (ℂ × ℂ) x x
  change (v,Metric.H q v p) + (0,Metric.T q v p) + (0,Metric.U q v p) =
    (v, Metric.H q v p + Metric.T q v p + Metric.U q v p)
  exact Prod.ext (by simp) rfl

def omega : TwoForm (ℂ × ℂ) X := fun x => totalForm q h₀ h₁ x

private theorem plot_regular {n : ℕ} {p : (Fin n → ℝ) → X} {z : Fin n → ℝ}
    {S : Set (Fin n → ℝ)} (ho : IsOpen S) (hz : z ∈ S)
    (hp : ContMDiffOn 𝓘(ℝ,Fin n → ℝ) R ∞ p S) :
    ContDiffAt ℝ ∞ (onPlot (omega q h₀ h₁) p) z ∧
      extDeriv (onPlot (omega q h₀ h₁) p) z = 0 := by
  let a := center (projection q h₀ h₁ (p z))
  let c := chartAt (ℂ × ℂ) (p z)
  let g := c ∘ p
  have h : ContMDiffOn R R ∞ c c.source := contMDiffOn_chart
  have hc : p z ∈ c.source := mem_chart_source _ _
  have hpz := hp.contMDiffAt (ho.mem_nhds hz)
  have hg : ContDiffAt ℝ ∞ g z := contMDiffAt_iff_contDiffAt.mp
    ((h.contMDiffAt (c.open_source.mem_nhds hc)).comp z hpz)
  have he : onPlot (omega q h₀ h₁) p =ᶠ[𝓝 z]
      fun t => (Metric.omegaX q (g t)).compContinuousLinearMap (fderiv ℝ g t) := by
    filter_upwards [ho.eventually_mem hz,hpz.continuousAt.eventually
      (c.open_source.eventually_mem hc)] with t ht hct
    have he₁ : (Metric.omegaX q (g t)).compContinuousLinearMap
        (show ℂ × ℂ →L[ℝ] ℂ × ℂ from mfderiv R R c (p t)) = totalForm q h₀ h₁ (p t) :=
      totalForm_chart q h₀ h₁ a _ hct
    have he₂ := mfderiv_comp t
      ((h.contMDiffAt (c.open_source.mem_nhds hct)).mdifferentiableAt (by simp))
      ((hp.contMDiffAt (ho.mem_nhds ht)).mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at he₂
    have he₃ : fderiv ℝ g t =
        (show ℂ × ℂ →L[ℝ] ℂ × ℂ from mfderiv R R c (p t)).comp
          (show (Fin n → ℝ) →L[ℝ] ℂ × ℂ from mfderiv 𝓘(ℝ,Fin n → ℝ) R p t) := he₂
    change (totalForm q h₀ h₁ (p t)).compContinuousLinearMap
      (show (Fin n → ℝ) →L[ℝ] ℂ × ℂ from mfderiv 𝓘(ℝ,Fin n → ℝ) R p t) = _
    rw [← he₁, he₃]
    rfl
  constructor
  · have hd := (contMDiffAt_iff_contDiffAt.mpr (hg.fderiv_right (m := ∞) (by simp)))
      |>.compContinuousLinearMapCLM (ι := Fin 2) (F₃ := ℝ)
    have hΩ := contMDiffAt_iff_contDiffAt.mpr ((Metric.omegaX_smooth q).contDiffAt.comp z hg)
    exact (contMDiffAt_iff_contDiffAt.mp (hd.clm_apply hΩ)).congr_of_eventuallyEq he
  · rw [he.extDeriv_eq, extDeriv_pullback ((Metric.omegaX_smooth q).differentiable
      (by simp) _) hg (by simp [minSmoothness]; infer_instance), Metric.omegaX_closed]
    exact ContinuousAlternatingMap.ext fun _ => rfl

theorem smooth_closed : SmoothTwo (omega q h₀ h₁) ∧ ClosedTwo (omega q h₀ h₁) :=
  ⟨fun _ _ ho hp _ hz => (plot_regular q h₀ h₁ ho hz hp).1.contDiffWithinAt,
    fun _ _ ho hp _ hz => (plot_regular q h₀ h₁ ho hz hp).2⟩



/-- The almost complex structure defined by the metric splitting may
differ from the original flat atlas. -/
def metricJ : AlmostComplex (ℂ × ℂ) X where
  J x := by
    let L := (LinearMap.snd ℝ ℂ ℂ).comp (liftMetric q h₀ h₁ x)
    let i : ℂ →ₗ[ℝ] ℂ := (LinearMap.mulLeft ℂ Complex.I).restrictScalars ℝ
    let b := i.comp (LinearMap.fst ℝ ℂ ℂ)
    exact b.prod ((L.comp b) + i.comp (LinearMap.snd ℝ ℂ ℂ - L.comp (LinearMap.fst ℝ ℂ ℂ)))
  sq x v := Metric.J_squared q (chartAt (ℂ × ℂ) x x) v

theorem omega_type : TypeEleven (metricJ q h₀ h₁) (omega q h₀ h₁) :=
  fun x v w => Metric.omegaX_type q (chartAt (ℂ × ℂ) x x) v w

theorem vertical_positive (x : X) (v : ℂ × ℂ)
    (hv : mfderiv R 𝓘(ℝ,ℂ) (projection q h₀ h₁) x v = 0) (hne : v ≠ 0) :
    0 < omega q h₀ h₁ x ![v,(metricJ q h₀ h₁).J x v] := by
  have h : v.1 = 0 := (projection_derivative q h₀ h₁ ℝ x v).symm.trans hv
  have hz : v.2 ≠ 0 := fun ht => hne (Prod.ext h ht)
  let p := chartAt (ℂ × ℂ) x x
  change 0 < Metric.omegaX q p ![v,Metric.J q p v]
  rw [Metric.omegaX_apply, Metric.vertical_J]
  have hh : Metric.vertical q p v = v.2 := by
    rw [show v = (0,v.2) from Prod.ext h rfl, Metric.vertical_zero]
  rw [hh]
  exact Metric.positive q _ _ hz



open Graphs.ComplexCoordinates

private theorem scale_inverse_smooth :
    ContDiff ℝ ∞ (fun p : ℂ × ℂ => (p.1, (Metric.factor q p.1)⁻¹ • p.2)) :=
  contDiff_fst.prodMk ((((Metric.factor_smooth q).comp contDiff_fst).inv
    (fun p : ℂ × ℂ => (Metric.factor_pos q p.1).ne')).smul contDiff_snd)

/-- Change from the flat fiber coordinate to the unitary one. -/
def gauge : (ℂ × ℂ) ≃ₜ (ℂ × ℂ) where
  toFun p := (p.1,Metric.unitary q p)
  invFun p := (p.1, (Metric.factor q p.1)⁻¹ • p.2)
  left_inv p := Prod.ext rfl (inv_smul_smul₀ (Metric.factor_pos q p.1).ne' p.2)
  right_inv p := Prod.ext rfl (smul_inv_smul₀ (Metric.factor_pos q p.1).ne' p.2)
  continuous_toFun := continuous_fst.prodMk (Metric.unitary_smooth q).continuous
  continuous_invFun := (scale_inverse_smooth q).continuous

def endomorphism (x : X) : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ := (metricJ q h₀ h₁).J x

private theorem gauge_smooth : ContDiff ℝ ∞ (gauge q) :=
  contDiff_fst.prodMk (Metric.unitary_smooth q)

private theorem gauge_derivative (p v : ℂ × ℂ) :
    fderiv ℝ (gauge q) p v = (v.1,fderiv ℝ (Metric.unitary q) p v) :=
  DFunLike.congr_fun ((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).prodMk
    (((Metric.unitary_smooth q).differentiable (by simp) p).hasFDerivAt)).fderiv v

/-- In these coordinates the derivative of the gauge is independent of
which flat chart is used. -/
theorem gauge_chart_derivative (x y : X) (hy : y ∈ (chartAt (ℂ × ℂ) x).source)
    (v : ℂ × ℂ) :
    realD (ℂ × ℂ) (ℂ × ℂ) ((chartAt (ℂ × ℂ) x).transHomeomorph (gauge q)) y v =
      (v.1,fderiv ℝ (Metric.unitary q) (chartAt (ℂ × ℂ) y y) v) := by
  let c := chartAt (ℂ × ℂ) x
  let p := chartAt (ℂ × ℂ) y y
  have hc := ((contMDiffOn_chart (I := R) (x := x) (n := ∞)).contMDiffAt
    (c.open_source.mem_nhds hy)).mdifferentiableAt (by simp)
  have hg : MDifferentiableAt R R (gauge q) (c y) :=
    mdifferentiableAt_iff_differentiableAt.mpr ((gauge_smooth q).differentiable (by simp) _)
  obtain ⟨m,n,he,hd⟩ := frame_shift q h₀ h₁ (center (projection q h₀ h₁ x)) y hy
  have he' : c y = Metric.shift q m n p := he
  have hd' : realD (ℂ × ℂ) (ℂ × ℂ) c y = fderiv ℝ (Metric.shift q m n) p := hd
  have hs : DifferentiableAt ℝ (Metric.shift q m n) p := by unfold Metric.shift; fun_prop
  have hu := (Metric.unitary_smooth q).differentiable (by simp) (Metric.shift q m n p)
  have h := fderiv_comp p (g := Metric.unitary q) hu hs
  rw [show Metric.unitary q ∘ Metric.shift q m n = Metric.unitary q from
    funext (Metric.unitary_shift h₀ m n)] at h
  change realD (ℂ × ℂ) (ℂ × ℂ) (gauge q ∘ c) y v = _
  rw [realD_comp y hg hc, realD_model, hd', he', ContinuousLinearMap.comp_apply, gauge_derivative]
  have hfst := congrArg Prod.fst (Metric.shift_deriv q m n p v)
  exact Prod.ext hfst (DFunLike.congr_fun h.symm v)

/-- A global complex atlas for the metric splitting, distinct in its
construction from the flat atlas of the source. -/
def metricCover : Cover (endomorphism q h₀ h₁) (ℂ × ℂ) where
  atPoint x :=
    { e := (chartAt (ℂ × ℂ) x).transHomeomorph (gauge q)
      forward := by
        intro y hy
        have hc := (contMDiffOn_chart (I := R) (x := x) (n := 1)).contMDiffAt
          ((chartAt (ℂ × ℂ) x).open_source.mem_nhds hy)
        exact (contMDiffAt_iff_contDiffAt.mpr ((gauge_smooth q).of_le
          (show (1 : ℕ∞ω) ≤ ∞ by simp)).contDiffAt).comp y hc
      inverse := by
        intro z hz
        have h : (gauge q).symm z ∈ (chartAt (ℂ × ℂ) x).target := hz
        have hc := (contMDiffOn_chart_symm (I := R) (x := x) (n := 1)).contMDiffAt
          ((chartAt (ℂ × ℂ) x).open_target.mem_nhds h)
        have hg : ContMDiffAt R R 1 (gauge q).symm z :=
          contMDiffAt_iff_contDiffAt.mpr ((scale_inverse_smooth q).of_le (by simp)).contDiffAt
        exact hc.comp z hg
      cr := by
        intro y hy v
        rw [gauge_chart_derivative q h₀ h₁ x y hy, gauge_chart_derivative q h₀ h₁ x y hy]
        exact Prod.ext rfl (Metric.gauge_identifies_J q (chartAt (ℂ × ℂ) y y) v) }
  mem x := mem_chart_source _ _

theorem metric_integrable :
    letI := (metricCover q h₀ h₁).charts
    IsManifold 𝓘(ℂ,ℂ × ℂ) 1 X ∧
      MDifferentiable 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ,ℂ) (projection q h₀ h₁) := by
  refine ⟨(metricCover q h₀ h₁).manifold,
    (metricCover q h₀ h₁).holomorphic_base
      ((projection_smooth q h₀ h₁ ℝ).mdifferentiable (by simp)) ?_⟩
  intro x v
  exact (projection_derivative q h₀ h₁ ℝ x (endomorphism q h₀ h₁ x v)).trans
    (congrArg (fun z : ℂ => I • z) (projection_derivative q h₀ h₁ ℝ x v).symm)

/-- The same coefficient in the unitary coordinates of the metric complex
structure. It is linear in the fiber variable. -/
def metricCoefficient (b : ℂ) : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) :=
  (ContinuousLinearMap.inr ℂ ℂ ℂ).comp
    ((-(Real.log q : ℂ) / 2 * b) • ContinuousLinearMap.snd ℂ ℂ ℂ)

theorem metric_higgs_chart (x y : X) (hy : y ∈ (chartAt (ℂ × ℂ) x).source) (b : ℂ) :
    realD (ℂ × ℂ) (ℂ × ℂ) ((metricCover q h₀ h₁).atPoint x).e y (higgs q h₀ h₁ y b) =
      metricCoefficient q b (((metricCover q h₀ h₁).atPoint x).e y) := by
  let c := chartAt (ℂ × ℂ) x
  let p := chartAt (ℂ × ℂ) y y
  obtain ⟨m,n,he,_⟩ := frame_shift q h₀ h₁ (center (projection q h₀ h₁ x)) y hy
  have he' : c y = Metric.shift q m n p := he
  refine (gauge_chart_derivative q h₀ h₁ x y hy (higgs q h₀ h₁ y b)).trans ?_
  change ((0 : ℂ),fderiv ℝ (Metric.unitary q) p (0,Metric.T q b p)) =
    (0,-(Real.log q : ℂ) / 2 * b * Metric.unitary q (c y))
  rw [Metric.unitary_deriv, Metric.vertical_zero, he', Metric.unitary_shift h₀]
  change ((0 : ℂ),Metric.factor q p.1 • (-(Real.log q : ℂ) / 2 * b * p.2)) =
    (0,-(Real.log q : ℂ) / 2 * b * (Metric.factor q p.1 • p.2))
  simp only [Complex.real_smul]
  exact Prod.ext rfl (mul_left_comm _ _ _)

def metricField (x : X) (b : ℂ) :=
  ((metricCover q h₀ h₁).atPoint x).field (fun y => higgs q h₀ h₁ y b)

theorem metricField_deriv (x : X) (z : ℂ × ℂ)
    (hz : z ∈ ((metricCover q h₀ h₁).atPoint x).e.target) (b : ℂ) :
    HasFDerivAt (metricField q h₀ h₁ x b) (metricCoefficient q b) z := by
  let c := ((metricCover q h₀ h₁).atPoint x).e
  apply (metricCoefficient q b).hasFDerivAt.congr_of_eventuallyEq
  filter_upwards [c.open_target.eventually_mem hz] with t ht
  exact (metric_higgs_chart q h₀ h₁ x _ (c.map_target ht) b).trans
    (congrArg (metricCoefficient q b) (c.right_inv ht))

theorem metricField_commute (x : X) (z : ℂ × ℂ)
    (hz : z ∈ ((metricCover q h₀ h₁).atPoint x).e.target) (a b : ℂ) :
    VectorField.lieBracket ℂ (metricField q h₀ h₁ x a) (metricField q h₀ h₁ x b) z = 0 := by
  let c := ((metricCover q h₀ h₁).atPoint x).e
  have he (v : ℂ) : metricField q h₀ h₁ x v z = metricCoefficient q v z :=
    (metric_higgs_chart q h₀ h₁ x _ (c.map_target hz) v).trans
      (congrArg (metricCoefficient q v) (c.right_inv hz))
  rw [VectorField.lieBracket, (metricField_deriv q h₀ h₁ x z hz a).fderiv,
    (metricField_deriv q h₀ h₁ x z hz b).fderiv, he a, he b, sub_eq_zero]
  change ((0 : ℂ), -(Real.log q : ℂ) / 2 * b * (-(Real.log q : ℂ) / 2 * a * z.2)) =
    (0, -(Real.log q : ℂ) / 2 * a * (-(Real.log q : ℂ) / 2 * b * z.2))
  exact Prod.ext rfl (mul_left_comm _ _ _)

end NonlinearBKNMorphism.GraphDegree.Noncompact
