import ComplexFiberBundle.Geometry.HodgeVariation.VerticalOperators
noncomputable section
open Set Filter
open scoped Topology ContDiff
open NonlinearHodge.PaperGeometry.HitchinSlice
namespace ComplexFiberBundle.Geometry.HodgeVariation.VerticalSlice
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {B G E Y : Type}
    [NormedAddCommGroup B] [NormedSpace ℂ B] [CompleteSpace B]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]

variable (D : HilbertDeformation (𝕜 := ℂ) G E Y) (C : B →L[ℂ] Y)

variable {A H K : Type} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    [NormedAddCommGroup H] [NormedSpace ℂ H]
    [NormedAddCommGroup K] [NormedSpace ℂ K]
    (M : B → DolbeaultGaugeModel A H K Y) (φ : K)
    (e : E ≃L[ℂ] H × K) (grp : G → Aˣ)


omit [CompleteSpace B] [CompleteSpace E] [CompleteSpace G] [CompleteSpace A] [CompleteSpace Y] in
/-- A moving base contributes only the partial derivative at the fixed
Higgs pair. The other summand is the fixed-curve linearization. -/
theorem relation_derivative (h : HolomorphicOperators M)
    (hr : D.residual =
      (fixedHiggsLinearization (M 0).dbar (M 0).bracket φ).comp e.toContinuousLinearMap) :
    HasFDerivAt (relation M φ e)
      (((fderiv ℂ (relation M φ e) 0).comp (ContinuousLinearMap.inl ℂ B E)).coprod
        D.residual) 0 := by
  have d := ((relation_smooth M φ e h).differentiableAt one_ne_zero).hasFDerivAt
  let z := ContinuousLinearMap.inr ℂ B E
  have d' : HasFDerivAt (relation M φ e)
      (fderiv ℂ (relation M φ e) 0) (z 0) := by simpa only [map_zero] using d
  have d₁ : HasFDerivAt (fixedHiggsEquation (M 0).dbar (M 0).bracket φ)
      (fixedHiggsLinearization (M 0).dbar (M 0).bracket φ) (e 0) :=
    by rw [map_zero]; exact fixedHiggsEquation_hasFDerivAt _ _ _
  have d₂ : HasFDerivAt (relation M φ e ∘ z) D.residual 0 := by
    rw [hr]
    exact d₁.comp _ e.toContinuousLinearMap.hasFDerivAt
  have he := (d'.comp _ z.hasFDerivAt).unique d₂
  refine d.congr_fderiv (ContinuousLinearMap.ext ?_)
  rintro ⟨b,v⟩
  let L := fderiv ℂ (relation M φ e) 0
  have h₁ : L (0,v) = D.residual v := DFunLike.congr_fun he v
  change L (b,v) = L (b,0) + D.residual v
  rw [← h₁,← map_add]
  simp

omit [CompleteSpace B] [CompleteSpace E] [CompleteSpace G] [CompleteSpace Y] in
theorem gauge_derivative (h : HolomorphicOperators M)
    (hg : grp 0 = 1) (hd : ContDiffAt ℂ 1 (fun g => (grp g : A)) 0)
    (i : G →L[ℂ] A) (di : HasFDerivAt (fun g => (grp g : A)) (-i) 0)
    (hi : D.gauge = (M 0).gaugeInCoordinates φ e i) :
    HasFDerivAt (gauge M φ e grp)
      (D.gauge.coprod (ContinuousLinearMap.snd ℂ B E)) 0 := by
  let W := gauge M φ e grp
  let L := fderiv ℂ W 0
  have d : HasFDerivAt W L 0 :=
    ((gauge_smooth M φ e grp h hd).differentiableAt one_ne_zero).hasFDerivAt
  let z := (ContinuousLinearMap.id ℂ G).prodMap (ContinuousLinearMap.inr ℂ B E)
  let y := (ContinuousLinearMap.inr ℂ G (B × E)).comp (ContinuousLinearMap.inl ℂ B E)
  have dz : HasFDerivAt W L (z 0) := by rw [map_zero]; exact d
  have dy : HasFDerivAt W L (y 0) := by rw [map_zero]; exact d
  have hz : HasFDerivAt (W ∘ z)
      (D.gauge.coprod (ContinuousLinearMap.id ℂ E)) 0 := by
    rw [hi]
    exact (M 0).actInCoordinates_hasFDerivAt φ e grp hg i di
  have hy : HasFDerivAt (W ∘ y) (0 : B →L[ℂ] E) 0 := by
    have he : W ∘ y = fun _ => 0 := by
      funext b
      change (M b).actInCoordinates φ e (grp 0) 0 = 0
      rw [hg,DolbeaultGaugeModel.actInCoordinates_one]
    rw [he]
    exact hasFDerivAt_const _ _
  have hez := (dz.comp _ z.hasFDerivAt).unique hz
  have hey := (dy.comp _ y.hasFDerivAt).unique hy
  refine d.congr_fderiv (ContinuousLinearMap.ext ?_)
  rintro ⟨g,b,v⟩
  have h₁ : L (g,(0,v)) = D.gauge g + v := DFunLike.congr_fun hez (g,v)
  have h₂ : L (0,(b,0)) = 0 := DFunLike.congr_fun hey b
  change L (g,b,v) = D.gauge g + v
  rw [← h₁,← add_zero (L (g,0,v)),← h₂,← map_add]
  simp

omit [CompleteSpace B] [CompleteSpace G] [CompleteSpace E] [CompleteSpace Y] in
/-- The varying Dolbeault equation has the covariance and derivative
identities needed for the vertical Hilbert splitting. -/
theorem dolbeault_vertical_equation (h : HolomorphicOperators M)
    (hc : (M 0).dbar φ = 0)
    (hr : D.residual =
      (fixedHiggsLinearization (M 0).dbar (M 0).bracket φ).comp e.toContinuousLinearMap)
    (hg : grp 0 = 1) (hd : ContDiffAt ℂ 1 (fun g => (grp g : A)) 0)
    (i : G →L[ℂ] A) (di : HasFDerivAt (fun g => (grp g : A)) (-i) 0)
    (hi : D.gauge = (M 0).gaugeInCoordinates φ e i) :
    VerticalEquation D ((fderiv ℂ (relation M φ e) 0).comp (ContinuousLinearMap.inl ℂ B E))
      (relation M φ e) (gauge M φ e grp) := by
  refine ⟨(M 0).equation_atZero φ e hc,relation_smooth M φ e h,
    relation_derivative D M φ e h hr,?_,?_,gauge_smooth M φ e grp h hd,
    gauge_derivative D M φ e grp h hg hd i di hi⟩
  · filter_upwards with p
    change (M p.1).actInCoordinates φ e (grp 0) p.2 = p.2
    rw [hg,DolbeaultGaugeModel.actInCoordinates_one]
  · filter_upwards with p
    exact (M p.2.1).equation_actInCoordinates_iff φ e (grp p.1) p.2.2

/-- Relative Dolbeault equations with a moving base and the represented
vertical complex gauge group give an actual local product of solutions.
The base is retained by the holomorphic section. -/
theorem dolbeault_relative_product (h : HolomorphicOperators M)
    (hc : (M 0).dbar φ = 0)
    (hr : D.residual =
      (fixedHiggsLinearization (M 0).dbar (M 0).bracket φ).comp e.toContinuousLinearMap)
    (hg : grp 0 = 1) (hd : ContDiffAt ℂ 1 (fun g => (grp g : A)) 0)
    (i : G →L[ℂ] A) (di : HasFDerivAt (fun g => (grp g : A)) (-i) 0)
    (hi : D.gauge = (M 0).gaugeInCoordinates φ e i) :
    ∃ P : SolutionProduct 1 (vertical (gauge M φ e grp)) (fun z => relation M φ e z = 0)
        0 (tangent D ((fderiv ℂ (relation M φ e) 0).comp (ContinuousLinearMap.inl ℂ B E))),
      ∀ p, (P.sectionMap p).1 = p.1 :=
  relative_product D _ (dolbeault_vertical_equation D M φ e grp h hc hr hg hd i di hi)

end ComplexFiberBundle.Geometry.HodgeVariation.VerticalSlice
