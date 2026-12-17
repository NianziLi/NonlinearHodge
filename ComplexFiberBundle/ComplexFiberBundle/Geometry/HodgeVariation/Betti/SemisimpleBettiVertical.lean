import ComplexFiberBundle.Geometry.HodgeVariation.Dolbeault.SemisimpleVerticalHitchin

/-! # The Betti complex structure pulled back by the relative comparison -/

noncomputable section

open Bundle Filter Set ContinuousLinearMap
open scoped Manifold Topology ContDiff

namespace NonlinearHodge.PaperGeometry.SemisimpleEnergy

open AdaptedFrames.Atlas CoverDolbeault

universe u

variable {X Y S E H B : Type u}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  [NormedAddCommGroup H] [NormedSpace ℂ H] [NormedSpace ℝ H] [IsScalarTower ℝ ℂ H]
  [NormedAddCommGroup B] [NormedSpace ℂ B] [NormedSpace ℝ B] [IsScalarTower ℝ ℂ B]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace Y] [ChartedSpace H Y]
  [TopologicalSpace S] [ChartedSpace B S]
  {f : X → S} {g : Y → S}

local notation "IX" => 𝓘(ℝ,E)
local notation "IY" => 𝓘(ℝ,H)
local notation "IB" => 𝓘(ℝ,B)
local notation "VX" => VerticalFiber (E := E) (B := B) f
local notation "VY" => VerticalFiber (E := H) (B := B) g

variable (F : Diffeomorph 𝓘(ℝ,E) 𝓘(ℝ,H) X Y ∞) (over : ∀ x, g (F x) = f x)

theorem comparisonDerivative_projects (over : ∀ x, g (F x) = f x)
    (x : X) (hf : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,B) f x)
    (hg : MDifferentiableAt 𝓘(ℂ,H) 𝓘(ℂ,B) g (F x)) (v : E) :
    TangentSequence.projection (E := H) (B := B) g (F x) (mfderiv IX IY F x v) =
      TangentSequence.projection (E := E) (B := B) f x v := by
  have h := mfderiv_comp_apply x
    (ChernConnection.mfderiv_real_of_holomorphic hg).mdifferentiableAt
    (F.mdifferentiable (by simp) x) v
  rw [show (g ∘ F : X → S) = f from funext over,
    (ChernConnection.mfderiv_real_of_holomorphic hf).mfderiv,
    (ChernConnection.mfderiv_real_of_holomorphic hg).mfderiv] at h
  exact h.symm

/-- The actual differential of the smooth comparison restricts to
inverse linear equivalences of the vertical kernels. -/
def comparisonVerticalEquiv (over : ∀ x, g (F x) = f x)
    (x : X) (hf : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,B) f x)
    (hg : MDifferentiableAt 𝓘(ℂ,H) 𝓘(ℂ,B) g (F x)) :
    VX x ≃L[ℝ] VY (F x) := by
  let d : E ≃L[ℝ] H := (F.toOpenPartialHomeomorph_mdifferentiable (by simp)).mfderiv
    (show x ∈ F.toHomeomorph.toOpenPartialHomeomorph.source from mem_univ _)
  have forward (v : VX x) : d v.val ∈ TangentSequence.Vertical (E := H) (B := B) g (F x) :=
    (comparisonDerivative_projects F over x hf hg v.val).trans v.property
  have hx : F.symm (F x) = x := F.symm_apply_apply x
  have inverse (w : VY (F x)) : d.symm w.val ∈ TangentSequence.Vertical (E := E) (B := B) f x := by
    have hover (y : Y) : f (F.symm y) = g y := by rw [← over (F.symm y),F.apply_symm_apply]
    have hf' : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,B) f (F.symm (F x)) := hx.symm ▸ hf
    have h := comparisonDerivative_projects F.symm hover (F x) hg hf' w.val
    rw [hx] at h
    exact h.trans w.property
  have hxv : Continuous (fun v : VX x => (v.val : E)) := continuous_subtype_val
  have hyv : Continuous (fun w : VY (F x) => (w.val : H)) := continuous_subtype_val
  refine {
    toFun := fun v => ⟨d v.val,forward v⟩
    invFun := fun w => ⟨d.symm w.val,inverse w⟩
    map_add' := fun v w => Subtype.ext (d.map_add v.val w.val)
    map_smul' := fun r v => by
      apply Subtype.ext
      let w : E := v.val
      change d ((r : ℂ) • w) = (r : ℂ) • d w
      calc
        d ((r : ℂ) • w) = d (r • w) := congrArg d (RCLike.real_smul_eq_coe_smul (K := ℂ) r w).symm
        _ = r • d w := d.map_smul r w
        _ = _ := RCLike.real_smul_eq_coe_smul (K := ℂ) r (d w)
    left_inv := fun v => Subtype.ext (d.symm_apply_apply v.val)
    right_inv := fun w => Subtype.ext (d.apply_symm_apply w.val)
    continuous_toFun := (d.continuous.comp hxv).subtype_mk forward
    continuous_invFun := (d.symm.continuous.comp hyv).subtype_mk inverse }

theorem comparisonVerticalEquiv_val
    (x : X) (hf : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,B) f x)
    (hg : MDifferentiableAt 𝓘(ℂ,H) 𝓘(ℂ,B) g (F x)) (v : VX x) :
    (comparisonVerticalEquiv F over x hf hg v).val = mfderiv IX IY F x v.val := rfl

theorem comparisonVerticalEquiv_symm_val
    (x : X) (hf : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,B) f x)
    (hg : MDifferentiableAt 𝓘(ℂ,H) 𝓘(ℂ,B) g (F x)) (w : VY (F x)) :
    ((comparisonVerticalEquiv F over x hf hg).symm w).val = mfderiv IY IX F.symm (F x) w.val := rfl

/-- The Betti complex structure on the original real relative tangent,
obtained by conjugating multiplication by i by the comparison derivative. -/
def bettiVerticalComplexStructure
    (hf : MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,B) f)
    (hg : MDifferentiable 𝓘(ℂ,H) 𝓘(ℂ,B) g) (x : X) : VX x →L[ℝ] VX x :=
  let d := comparisonVerticalEquiv F over x (hf x) (hg (F x))
  d.symm.toContinuousLinearMap.comp ((verticalComplexI (E := H) (B := B) (f := g) (F x)).comp
    d.toContinuousLinearMap)

theorem bettiVerticalComplexStructure_square
    (hf : MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,B) f)
    (hg : MDifferentiable 𝓘(ℂ,H) 𝓘(ℂ,B) g) (x : X) (v : VX x) :
    let J := bettiVerticalComplexStructure F over hf hg x
    J (J v) = -v := by
  let d := comparisonVerticalEquiv F over x (hf x) (hg (F x))
  let I := verticalComplexI (E := H) (B := B) (f := g) (F x)
  change d.symm (I (d (d.symm (I (d v))))) = -v
  rw [d.apply_symm_apply,verticalComplexI_square,map_neg,d.symm_apply_apply]

section HarmonicRepresentatives

variable {P Q : Type u} [AddCommGroup P] [Module ℂ P] [AddCommGroup Q] [Module ℂ Q]

/-- The Hitchin formula on harmonic representatives implies the
anticommutation on the vertical tangent. The tangent comparison must
represent every vertical tangent vector by a harmonic pair. -/
theorem bettiVerticalComplexStructure_anticommute_of_harmonic
    (hf : MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,B) f)
    (hg : MDifferentiable 𝓘(ℂ,H) 𝓘(ℂ,B) g) (x : X)
    (harmonic : Submodule ℂ (P × Q)) (adj : P ≃ₛₗ[starRingEnd ℂ] Q)
    (tangent : harmonic →ₗ[ℂ] VX x) (onto : Function.Surjective tangent)
    (stable : ∀ r : harmonic, harmonicJ adj r.val ∈ harmonic)
    (action : ∀ r : harmonic, bettiVerticalComplexStructure F over hf hg x (tangent r) =
      tangent ⟨harmonicJ adj r.val,stable r⟩) (v : VX x) :
    verticalComplexI (E := E) (B := B) (f := f) x (bettiVerticalComplexStructure F over hf hg x v) =
      -(bettiVerticalComplexStructure F over hf hg x (verticalComplexI (E := E) (B := B) (f := f) x v)) := by
  obtain ⟨r,rfl⟩ := onto v
  let J := bettiVerticalComplexStructure F over hf hg x
  let jr : harmonic := ⟨harmonicJ adj r.val,stable r⟩
  have h : (⟨harmonicJ adj (Complex.I • r : harmonic).val,stable (Complex.I • r)⟩ : harmonic) =
      (-Complex.I) • jr := Subtype.ext (harmonicJ_smul_I adj r.val)
  change Complex.I • J (tangent r) = -(J (Complex.I • tangent r))
  rw [← tangent.map_smul Complex.I r]
  change Complex.I • bettiVerticalComplexStructure F over hf hg x (tangent r) =
    -(bettiVerticalComplexStructure F over hf hg x (tangent (Complex.I • r)))
  rw [action r,action (Complex.I • r),h,map_smul,neg_smul,neg_neg]

end HarmonicRepresentatives

section ChartDerivative

variable {V W ι κ : Type u}
  [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedSpace ℝ W] [IsScalarTower ℝ ℂ W]
  {U : OpenCover X ι} {Q : OpenCover Y κ}
  (k : AdaptedFrames.Atlas (E := E) (B := B) f U V)
  (l : AdaptedFrames.Atlas (E := H) (B := B) g Q W)

/-- The relative comparison written in adapted charts. -/
def comparisonInCharts (i : ι) (j : κ) : B × V → B × W :=
  (l.chart j) ∘ F ∘ (k.chart i).symm

/-- Its derivative restricted to the vertical block. -/
def comparisonVerticalBlock (i : ι) (j : κ) (z : B × V) : V →L[ℝ] W :=
  (ContinuousLinearMap.snd ℝ B W).comp
    ((fderiv ℝ (comparisonInCharts F k l i j) z).comp (ContinuousLinearMap.inr ℝ B V))

/-- The derivative in adapted charts is the actual tangent derivative
expressed in their frames. -/
theorem comparisonInCharts_fderiv (hinv : k.InverseHolomorphic)
    (i : ι) (j : κ) {x : X} (hi : x ∈ U.U i) (hj : F x ∈ Q.U j) :
    fderiv ℝ (comparisonInCharts F k l i j) (k.chart i x) =
      ((l.totalD j ⟨F x,hj⟩).toContinuousLinearMap.restrictScalars ℝ).comp
        ((mfderiv IX IY F x).comp ((k.totalD i ⟨x,hi⟩).symm.toContinuousLinearMap.restrictScalars ℝ)) := by
  have hx : (k.chart i).symm (k.chart i x) = x := (k.chart i).left_inv ((k.source i).symm ▸ hi)
  have hki := k.inverse_chart_derivative hinv i ⟨x,hi⟩
  have hin := ChernConnection.mfderiv_real_of_holomorphic hki.mdifferentiableAt
  rw [hki.mfderiv] at hin
  have hlj := l.total_chart_derivative j ⟨F x,hj⟩
  have hout := ChernConnection.mfderiv_real_of_holomorphic hlj.mdifferentiableAt
  rw [hlj.mfderiv] at hout
  have hmid : HasMFDerivAt IX IY F ((k.chart i).symm (k.chart i x)) (mfderiv IX IY F x) := by
    rw [hx]
    exact (F.mdifferentiable (by simp) x).hasMFDerivAt
  have hout' : HasMFDerivAt IY 𝓘(ℝ,B × W) (l.chart j) (F ((k.chart i).symm (k.chart i x)))
      ((l.totalD j ⟨F x,hj⟩).toContinuousLinearMap.restrictScalars ℝ) := by
    rw [hx]
    exact hout
  have hcomp : HasMFDerivAt 𝓘(ℝ,B × V) 𝓘(ℝ,B × W) (comparisonInCharts F k l i j) (k.chart i x)
      (((l.totalD j ⟨F x,hj⟩).toContinuousLinearMap.restrictScalars ℝ).comp
        ((mfderiv IX IY F x).comp ((k.totalD i ⟨x,hi⟩).symm.toContinuousLinearMap.restrictScalars ℝ))) :=
    hout'.comp (k.chart i x) (hmid.comp (k.chart i x) hin)
  have hfinal : HasFDerivAt (comparisonInCharts F k l i j)
      (((l.totalD j ⟨F x,hj⟩).toContinuousLinearMap.restrictScalars ℝ).comp
        ((mfderiv IX IY F x).comp ((k.totalD i ⟨x,hi⟩).symm.toContinuousLinearMap.restrictScalars ℝ)))
      (k.chart i x) := hasMFDerivAt_iff_hasFDerivAt.mp hcomp
  exact hfinal.fderiv

theorem comparisonVerticalBlock_apply (hinv : k.InverseHolomorphic)
    (i : ι) (j : κ) {x : X} (hi : x ∈ U.U i) (hj : F x ∈ Q.U j) (w : V) :
    comparisonVerticalBlock F k l i j (k.chart i x) w =
      (l.totalD j ⟨F x,hj⟩ (mfderiv IX IY F x ((k.totalD i ⟨x,hi⟩).symm (0,w)))).2 := by
  unfold comparisonVerticalBlock
  rw [comparisonInCharts_fderiv F k l hinv i j hi hj]
  rfl

variable [FiniteDimensional ℂ E] [FiniteDimensional ℂ H] [FiniteDimensional ℂ B]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  [IsManifold 𝓘(ℂ,E) 1 X] [IsManifold 𝓘(ℂ,H) 1 Y]

/-- The actual matrix of the relative comparison varies smoothly in the
two adapted charts. -/
theorem comparisonVerticalBlock_contDiffAt (hinv : k.InverseHolomorphic)
    (hlinv : l.InverseHolomorphic) (i : ι) (j : κ) {x : X}
    (hi : x ∈ U.U i) (hj : F x ∈ Q.U j) :
    ContDiffAt ℝ ∞ (comparisonVerticalBlock F k l i j) (k.chart i x) := by
  have hsi : x ∈ (k.chart i).source := (k.source i).symm ▸ hi
  have hx := (k.chart i).left_inv hsi
  have inv : ContMDiffAt 𝓘(ℝ,B × V) IX ∞ (k.chart i).symm (k.chart i x) := by
    apply Submersion.smoothAt_of_holomorphicCoordinate (k.chart i).open_target
    · intro z hz
      have hxz := (k.chart i).map_target hz
      have h := hinv i ⟨(k.chart i).symm z,by simpa only [k.source i] using! hxz⟩
      simpa only [Subtype.coe_mk,(k.chart i).right_inv hz] using h
    · exact (k.chart i).map_source hsi
  have middle : ContMDiffAt IX IY ∞ F ((k.chart i).symm (k.chart i x)) := by
    rw [hx]
    exact F.contMDiff x
  have outer : ContMDiffAt IY 𝓘(ℝ,B × W) ∞ (l.chart j) (F ((k.chart i).symm (k.chart i x))) := by
    rw [hx]
    exact l.verticalBundle_chart_real_smooth hlinv j ((l.source j).symm ▸ hj)
  have hc : ContMDiffAt 𝓘(ℝ,B × V) 𝓘(ℝ,B × W) ∞ (comparisonInCharts F k l i j) (k.chart i x) :=
    outer.comp (k.chart i x) (middle.comp (k.chart i x) inv)
  have h := hc.contDiffAt
  have dh := h.fderiv_right (m := ∞) (by simp)
  exact contDiffAt_const.clm_comp (dh.clm_comp contDiffAt_const)

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ H] [FiniteDimensional ℂ B]
  [IsManifold 𝓘(ℂ,E) 1 X] [IsManifold 𝓘(ℂ,H) 1 Y] in
/-- In adapted coordinates the pulled-back Betti structure is the
vertical block of the inverse comparison, followed from right to left
by multiplication by i and the forward vertical block. -/
theorem bettiVerticalMatrix_eq_blocks (hinv : k.InverseHolomorphic) (hlinv : l.InverseHolomorphic)
    (i : ι) (j : κ) {x : X} (hi : x ∈ U.U i) (hj : F x ∈ Q.U j) (v : V) :
    k.verticalChartEquiv i ⟨x,hi⟩
      (bettiVerticalComplexStructure F over k.holomorphic l.holomorphic x
        ((k.verticalChartEquiv i ⟨x,hi⟩).symm v)) =
    comparisonVerticalBlock F.symm l k j i (l.chart j (F x))
      (Complex.I • comparisonVerticalBlock F k l i j (k.chart i x) v) := by
  let e := k.verticalChartEquiv i ⟨x,hi⟩
  let e' := l.verticalChartEquiv j ⟨F x,hj⟩
  let D := comparisonVerticalEquiv F over x (k.holomorphic x) (l.holomorphic (F x))
  have forward : comparisonVerticalBlock F k l i j (k.chart i x) v = e' (D (e.symm v)) := by
    rw [comparisonVerticalBlock_apply F k l hinv i j hi hj]
    rfl
  have hi' : F.symm (F x) ∈ U.U i := by simpa only [F.symm_apply_apply] using hi
  have same : (⟨F.symm (F x),hi'⟩ : U.U i) = ⟨x,hi⟩ := Subtype.ext (F.symm_apply_apply x)
  have backward (w : W) :
      comparisonVerticalBlock F.symm l k j i (l.chart j (F x)) w = e (D.symm (e'.symm w)) := by
    rw [comparisonVerticalBlock_apply F.symm l k hlinv j i hj hi' w,same]
    rfl
  change e (D.symm (Complex.I • D (e.symm v))) = _
  rw [forward,backward,← e'.map_smul,e'.symm_apply_apply]

/-- The relative smooth comparison supplies all the smoothness required
of the Betti complex structure on the constructed vertical tangent
bundle. Its local matrices are computed from actual chart derivatives. -/
theorem bettiVerticalComplexStructure_contMDiffInCoordinates
    (hinv : k.InverseHolomorphic) (hlinv : l.InverseHolomorphic) :
    let p := k.verticalPrebundle hinv
    letI := p.totalSpaceTopology
    letI := p.toFiberBundle
    letI := p.toVectorBundle
    ∀ x : X, ContMDiffAt IX 𝓘(ℝ,V →L[ℝ] V) ∞
      (fun y => inCoordinates V VX V VX x y x y
        (bettiVerticalComplexStructure F over k.holomorphic l.holomorphic y)) x := by
  intro p x
  letI := p.totalSpaceTopology
  letI := p.toFiberBundle
  letI := p.toVectorBundle
  let i := Classical.choose (U.covers x)
  have hi : x ∈ U.U i := Classical.choose_spec (U.covers x)
  obtain ⟨j,hj⟩ := Q.covers (F x)
  let e := trivializationAt V VX x
  have he : e.baseSet = U.U i := rfl
  let forward y := comparisonVerticalBlock F k l i j (k.chart i y)
  let backward y := comparisonVerticalBlock F.symm l k j i (l.chart j (F y))
  have hchart : ContMDiffAt IX 𝓘(ℝ,B × V) ∞ (k.chart i) x :=
    k.verticalBundle_chart_real_smooth hinv i (by rw [k.source i]; exact hi)
  have hchart' : ContMDiffAt IY 𝓘(ℝ,B × W) ∞ (l.chart j) (F x) :=
    l.verticalBundle_chart_real_smooth hlinv j (by rw [l.source j]; exact hj)
  have hf : ContMDiffAt IX 𝓘(ℝ,V →L[ℝ] W) ∞ forward x :=
    (comparisonVerticalBlock_contDiffAt F k l hinv hlinv i j hi hj).contMDiffAt.comp x hchart
  have hi' : F.symm (F x) ∈ U.U i := by simpa only [F.symm_apply_apply] using hi
  have hb0 : ContMDiffAt 𝓘(ℝ,B × W) 𝓘(ℝ,W →L[ℝ] V) ∞
      (comparisonVerticalBlock F.symm l k j i) (l.chart j (F x)) :=
    (comparisonVerticalBlock_contDiffAt F.symm l k hlinv hinv j i (x := F x) hj hi').contMDiffAt
  have hcoord : ContMDiffAt IX 𝓘(ℝ,B × W) ∞ ((l.chart j) ∘ F) x :=
    ContMDiffAt.comp (f := (F : X → Y)) (g := l.chart j) x hchart' (F.contMDiff x)
  have hb : ContMDiffAt IX 𝓘(ℝ,W →L[ℝ] V) ∞ backward x :=
    ContMDiffAt.comp (f := (l.chart j) ∘ F) (g := comparisonVerticalBlock F.symm l k j i)
      x hb0 hcoord
  let I := Complex.I • ContinuousLinearMap.id ℝ W
  have hI : ContMDiffAt IX 𝓘(ℝ,W →L[ℝ] W) ∞ (fun _ : X => I) x := contMDiffAt_const
  apply (hb.clm_comp (hI.clm_comp hf)).congr_of_eventuallyEq
  have hnear : ∀ᶠ y in 𝓝 x, F y ∈ Q.U j :=
    F.continuous.continuousAt ((Q.U j).isOpen.mem_nhds hj)
  filter_upwards [(U.U i).isOpen.mem_nhds hi,hnear] with y hy hy'
  have hyE : y ∈ e.baseSet := he.symm ▸ hy
  rw [inCoordinates_eq hyE hyE]
  apply ContinuousLinearMap.ext
  intro v
  let ey := e.continuousLinearEquivAt ℝ y hyE
  let ky := k.verticalChartEquiv i ⟨y,hy⟩
  have same (w : VX y) : ey w = ky w := by
    change (k.verticalPretrivialization i (TotalSpace.mk' (E := VX) V y w)).2 = ky w
    exact congrArg Prod.snd (k.verticalPretrivialization_apply i hy w)
  have sameInv : ey.symm v = ky.symm v := by
    apply ky.injective
    rw [← same,ey.apply_symm_apply,ky.apply_symm_apply]
  change ey (bettiVerticalComplexStructure F over k.holomorphic l.holomorphic y (ey.symm v)) =
    backward y (Complex.I • forward y v)
  rw [same,sameInv]
  exact bettiVerticalMatrix_eq_blocks F over k l hinv hlinv i j hy hy' v

/-- The two holomorphic submersions and their smooth relative comparison
supply the complex structures and their regularity for the normalized
twist. Anticommutation is the remaining hyperkähler input. -/
def verticalHitchinTwistOfComparison
    (hinv : k.InverseHolomorphic) (hlinv : l.InverseHolomorphic)
    (anti : ∀ x v, verticalComplexI (E := E) (B := B) (f := f) x
        (bettiVerticalComplexStructure F over k.holomorphic l.holomorphic x v) =
      -(bettiVerticalComplexStructure F over k.holomorphic l.holomorphic x
        (verticalComplexI (E := E) (B := B) (f := f) x v))) :=
  k.verticalHitchinTwist hinv (bettiVerticalComplexStructure F over k.holomorphic l.holomorphic)
    (bettiVerticalComplexStructure_contMDiffInCoordinates F over k l hinv hlinv)
    (bettiVerticalComplexStructure_square F over k.holomorphic l.holomorphic) anti

/-- The harmonic description of the Betti complex structure supplies
the anticommutation needed to construct the global twisting map. -/
def verticalHitchinTwistOfHarmonicComparison
    (hinv : k.InverseHolomorphic) (hlinv : l.InverseHolomorphic)
    {P R : X → Type u} [∀ x, AddCommGroup (P x)] [∀ x, Module ℂ (P x)]
    [∀ x, AddCommGroup (R x)] [∀ x, Module ℂ (R x)]
    (representatives : ∀ x, ∃ (harmonic : Submodule ℂ (P x × R x))
      (adj : P x ≃ₛₗ[starRingEnd ℂ] R x) (tangent : harmonic →ₗ[ℂ] VX x)
      (stable : ∀ r : harmonic, harmonicJ adj r.val ∈ harmonic),
      Function.Surjective tangent ∧
        ∀ r : harmonic, bettiVerticalComplexStructure F over k.holomorphic l.holomorphic x (tangent r) =
          tangent ⟨harmonicJ adj r.val,stable r⟩) :=
  verticalHitchinTwistOfComparison F over k l hinv hlinv (fun x v => by
    obtain ⟨harmonic,adj,tangent,stable,onto,action⟩ := representatives x
    exact bettiVerticalComplexStructure_anticommute_of_harmonic F over k.holomorphic l.holomorphic x
      harmonic adj tangent onto stable action v)

end ChartDerivative

end NonlinearHodge.PaperGeometry.SemisimpleEnergy

namespace NonlinearHodge.PaperGeometry.SemisimpleEnergy

open AdaptedFrames.Atlas

universe u

variable {X Y S Z E H B W : Type u}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup H] [NormedSpace ℂ H]
  [NormedAddCommGroup B] [NormedSpace ℂ B]
  [NormedAddCommGroup W] [NormedSpace ℂ W]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace Y] [ChartedSpace H Y]
  [TopologicalSpace S] [ChartedSpace B S] [TopologicalSpace Z] [ChartedSpace W Z]
  {f : X → S} {g : Y → S}

local notation "IX" => 𝓘(ℝ,E)
local notation "IY" => 𝓘(ℝ,H)
local notation "IW" => 𝓘(ℝ,W)
local notation "IP" => ModelWithCorners.prod 𝓘(ℝ,B) IW
local notation "VX" => VerticalFiber (E := E) (B := B) f

/-- When a marking is obtained from the smooth comparison and a
holomorphic Betti coordinate, its vertical complex structure is
precisely the structure pulled back from the de Rham space. -/
theorem bettiVerticalComplexStructure_eq_marked_i
    (F : Diffeomorph IX IY X Y ∞) (over : ∀ x, g (F x) = f x)
    (hf : MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,B) f)
    (hg : MDifferentiable 𝓘(ℂ,H) 𝓘(ℂ,B) g)
    (mark : Diffeomorph IX IP X (S × Z) ω) (projects : ∀ z, (mark z).1 = f z)
    {x : X} {q : Y → Z} (hol : MDifferentiableAt 𝓘(ℂ,H) 𝓘(ℂ,W) q (F x))
    (fiber_germ : (Prod.snd ∘ mark : X → Z) =ᶠ[𝓝 x] q ∘ F) :
    (bettiVerticalComplexStructure F over hf hg x).toLinearMap =
      markedVerticalComplexStructure mark projects x (hf x) (Complex.I • LinearMap.id) := by
  let d := comparisonVerticalEquiv F over x (hf x) (hg (F x))
  let e := markedVerticalEquiv mark projects x (hf x)
  let dq : H →L[ℂ] W := mfderiv 𝓘(ℂ,H) 𝓘(ℂ,W) q (F x)
  have hq := ChernConnection.mfderiv_real_of_holomorphic hol
  have hh := fiber_germ.mfderiv_eq (I := IX) (I' := IW)
  rw [mfderiv_comp x (I' := IP) mdifferentiableAt_snd (mark.mdifferentiable (by simp) x),
    mfderiv_snd, mfderiv_comp x hq.mdifferentiableAt (F.mdifferentiable (by simp) x), hq.mfderiv] at hh
  have frame (v : VX x) : e v = dq (d v).val :=
    DFunLike.congr_fun hh v.val
  apply LinearMap.ext
  intro v
  apply e.injective
  change e (d.symm (Complex.I • d v)) = e (transportEnd e (Complex.I • LinearMap.id) v)
  rw [transportEnd_map,frame (d.symm (Complex.I • d v)),d.apply_symm_apply,frame v]
  let w : H := (d v).val
  change dq (Complex.I • w) = Complex.I • dq w
  exact dq.map_smul Complex.I w

end NonlinearHodge.PaperGeometry.SemisimpleEnergy

