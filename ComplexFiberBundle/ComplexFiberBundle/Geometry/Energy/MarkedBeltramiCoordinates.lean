import ComplexFiberBundle.Geometry.HodgeVariation.HitchinChernFrameTransfer

noncomputable section
open Complex LieAlgebra Filter
open scoped Manifold ContDiff Topology ComplexConjugate
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open NzLean.VariationNonabelianHodgeStructure.HarmonicAdjointSwap
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
open ComplexFiberBundle.Geometry.HodgeVariation.MarkedHolonomyTangent
open ComplexFiberBundle.Geometry.HodgeVariation.ParallelConnectionVariation
open ComplexFiberBundle.Geometry.HodgeVariation.SemiharmonicLiftFlatClass
open ComplexFiberBundle.Geometry.HodgeVariation.ChernFrameTransfer

namespace ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000

variable {X : Type*} [TopologicalSpace X] {p : X} {ι κ : Type*}
  {A : ParallelCover X p κ}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
  {G : Type*} [Group G] [TopologicalSpace G]
  [ChartedSpace V G] {D : Transport X G} {K : CompactForm V G}
  {j : CurveAtlas X ι} {L : Type*}
  [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
  {J : AdjointFrames j L} {P : HiggsData J} {C : CentralConnection P}
  [FiniteDimensional ℝ V]

variable (B : Frames V A D C) (R : ReducedSurface V A D K)

/-- The inverse coordinate change, specified by the two actual charts,
is real smooth on the image of the holomorphic patch. -/
def InverseChartsSmooth : Prop :=
  ∀ i z, z ∈ (j.e i).target →
    ContDiffAt ℝ ∞ (fun w => j.e i (A.point (B.chart i) w)) (B.coord i z)

/-- Both coordinate systems describe the same central complex structure. -/
def CenterCompatible : Prop :=
  ∀ i z, z ∈ (j.e i).target → ∀ v : ℂ,
    R.surface.value (B.chart i) (B.coord i z) (fderiv ℝ (B.coord i) z v) =
      fderiv ℝ (B.coord i) z (Complex.I * v)

private def inverseCoord (i : ι) (w : ℂ) := j.e i (A.point (B.chart i) w)

private def backD (i : ι) (z : ℂ) :=
  fderiv ℝ (inverseCoord B i) (B.coord i z)

private lemma backD_smooth (hl : InverseChartsSmooth B)
    (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) : ContDiffAt ℝ ∞ (backD B i) z := by
  have h : ContDiffAt ℝ ∞ (fderiv ℝ (inverseCoord B i)) (B.coord i z) :=
    (hl i z hz).fderiv_right (by simp)
  exact h.comp z (B.smooth i z hz)

private lemma coord_point (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) :
    A.point (B.chart i) (B.coord i z) = (j.e i).symm z :=
  (A.chart (B.chart i)).left_inv (B.sub i _ ((j.e i).map_target hz))

private lemma backD_left (hl : InverseChartsSmooth B)
    (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) (v : ℂ) :
    backD B i z (fderiv ℝ (B.coord i) z v) = v := by
  have hc : DifferentiableAt ℝ (B.coord i) z := (B.smooth i z hz).differentiableAt (by simp)
  have hh : DifferentiableAt ℝ (inverseCoord B i) (B.coord i z) :=
    (hl i z hz).differentiableAt (by simp)
  have he : inverseCoord B i ∘ B.coord i =ᶠ[𝓝 z] id := by
    filter_upwards [(j.e i).open_target.mem_nhds hz] with w hw
    simp only [Function.comp_apply,inverseCoord,coord_point B i w hw,(j.e i).right_inv hw,id_eq]
  have h := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp z hh hc, fderiv_id] at h
  exact DFunLike.congr_fun h v

private lemma coordD_inj (hl : InverseChartsSmooth B)
    (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) :
    Function.Injective (fderiv ℝ (B.coord i) z) :=
  Function.LeftInverse.injective (backD_left B hl i z hz)

private lemma backD_right (hl : InverseChartsSmooth B)
    (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) (v : ℂ) :
    fderiv ℝ (B.coord i) z (backD B i z v) = v := by
  have hs := (LinearMap.injective_iff_surjective
    (f := (fderiv ℝ (B.coord i) z).toLinearMap)).mp (coordD_inj B hl i z hz)
  obtain ⟨w,rfl⟩ := hs v
  exact congrArg _ (backD_left B hl i z hz w)

private lemma coordD_change (i k : ι) (x : X)
    (hi : x ∈ (j.e i).source) (hk : x ∈ (j.e k).source) (v : ℂ) :
    fderiv ℝ (A.cross (B.chart i) (B.chart k)) (B.coord i (j.e i x))
      (fderiv ℝ (B.coord i) (j.e i x) v) =
    fderiv ℝ (B.coord k) (j.e k x) (j.jac i k x * v) := by
  let t := fun z => j.e k ((j.e i).symm z)
  let g := A.cross (B.chart i) (B.chart k)
  have hz := (j.e i).map_source hi
  have hx : t (j.e i x) = j.e k x := by simp only [t,(j.e i).left_inv hi]
  have hp : A.point (B.chart i) (B.coord i (j.e i x)) = x :=
    (coord_point B i _ hz).trans ((j.e i).left_inv hi)
  have hmem : A.point (B.chart i) (B.coord i (j.e i x)) ∈ (A.chart (B.chart k)).source := by
    rw [hp]
    exact B.sub k x hk
  have hg : DifferentiableAt ℝ g (B.coord i (j.e i x)) :=
    (A.smooth_change (B.chart i) (B.chart k) _ hmem).differentiableAt (by simp)
  have ht := (j.compatible i k x hi hk).hasDerivAt.hasFDerivAt.restrictScalars ℝ
  have hi' : DifferentiableAt ℝ (B.coord i) (j.e i x) :=
    (B.smooth i _ hz).differentiableAt (by simp)
  have hk' : HasFDerivAt (B.coord k) (fderiv ℝ (B.coord k) (j.e k x)) (t (j.e i x)) := by
    rw [hx]
    exact ((B.smooth k _ ((j.e k).map_source hk)).differentiableAt (by simp)).hasFDerivAt
  have he : g ∘ B.coord i =ᶠ[𝓝 (j.e i x)] B.coord k ∘ t := by
    have he' : (j.e i).symm (j.e i x) ∈ (j.e k).source := by rwa [(j.e i).left_inv hi]
    filter_upwards [(j.e i).open_target.mem_nhds hz,
      (j.e i).continuousAt_symm hz ((j.e k).open_source.mem_nhds he')] with z hz' hkz
    change A.chart (B.chart k) (A.point (B.chart i) (B.coord i z)) =
      B.coord k (j.e k ((j.e i).symm z))
    rw [coord_point B i z hz',B.coord_at k _ hkz]
  have h := (hg.hasFDerivAt.comp _ hi'.hasFDerivAt).unique
    ((hk'.comp (j.e i x) ht).congr_of_eventuallyEq he)
  rw [mul_comm (j.jac i k x)]
  exact DFunLike.congr_fun h v

private def coeff (μ : Beltrami R.surface) (i : ι) (z : ℂ) : ℂ :=
  backD B i z (μ.value (B.chart i) (B.coord i z) (fderiv ℝ (B.coord i) z 1))

private lemma coeff_smooth (hl : InverseChartsSmooth B) (μ : Beltrami R.surface)
    (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) :
    ContDiffAt ℝ ∞ (coeff B R μ i) z := by
  have hc : ContDiffAt ℝ ∞ (B.coord i) z := B.smooth i z hz
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ (B.coord i)) z := hc.fderiv_right (by simp)
  exact (backD_smooth B hl i z hz).clm_apply
    (((μ.smooth (B.chart i)).contDiffAt.comp z hc).clm_apply (hd.clm_apply contDiffAt_const))

private lemma coeff_eval (hc : CenterCompatible B R) (hl : InverseChartsSmooth B)
    (μ : Beltrami R.surface) (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) (v : ℂ) :
    μ.value (B.chart i) (B.coord i z) (fderiv ℝ (B.coord i) z v) =
      fderiv ℝ (B.coord i) z (coeff B R μ i z * starRingEnd ℂ v) := by
  let M := μ.value (B.chart i) (B.coord i z)
  let T := fderiv ℝ (B.coord i) z
  let m := coeff B R μ i z
  have h1 : M (T 1) = T m := (backD_right B hl i z hz _).symm
  have hI : M (T I) = T (-(I * m)) := by
    have c := hc i z hz 1
    rw [mul_one] at c
    calc
      _ = M (R.surface.value (B.chart i) (B.coord i z) (T 1)) := congrArg M c.symm
      _ = -R.surface.value (B.chart i) (B.coord i z) (M (T 1)) := μ.anti _ _ _
      _ = _ := by rw [h1,map_neg]; exact congrArg Neg.neg (hc i z hz m)
  have hv : v.re • (1:ℂ) + v.im • I = v := by
    rw [Complex.real_smul,Complex.real_smul,mul_one,Complex.re_add_im]
  have hconj : m * starRingEnd ℂ v = v.re • m + v.im • (-(I * m)) := by
    rw [Complex.real_smul,Complex.real_smul,
      show starRingEnd ℂ v = (v.re : ℂ) - v.im * I by apply Complex.ext <;> simp]
    ring
  change M (T v) = T (m * starRingEnd ℂ v)
  rw [hconj,← congrArg (fun w => M (T w)) hv,map_add,map_smul,map_smul,
    map_add,map_smul,map_smul,h1,hI,map_add,map_smul,map_smul]

/-- Pull the real velocity of the complex structure to the central
holomorphic charts. Its coefficient is read on the real vector 1. -/
def markedBeltrami (hc : CenterCompatible B R) (hl : InverseChartsSmooth B)
    (μ : Beltrami R.surface) : BeltramiRep j where
  v := coeff B R μ
  smooth := coeff_smooth B R hl μ
  law i k x hi hk := by
    have hi' := (j.e i).map_source hi
    have hk' := (j.e k).map_source hk
    have hp := (coord_point B i _ hi').trans ((j.e i).left_inv hi)
    have hmem : A.point (B.chart i) (B.coord i (j.e i x)) ∈ (A.chart (B.chart k)).source := by
      rw [hp]
      exact B.sub k x hk
    have he : A.cross (B.chart i) (B.chart k) (B.coord i (j.e i x)) =
        B.coord k (j.e k x) := by
      rw [ParallelCover.cross,hp,B.coord_at k x hk]
    have h := μ.glue _ _ _ hmem (fderiv ℝ (B.coord i) (j.e i x) 1)
    rw [he,coeff_eval B R hc hl μ _ _ hi',map_one,mul_one,coordD_change B i k x hi hk,
      coordD_change B i k x hi hk,mul_one,coeff_eval B R hc hl μ _ _ hk'] at h
    rw [mul_comm (conj _)]
    exact coordD_inj B hl k _ hk' h

theorem markedBeltrami_apply (hc : CenterCompatible B R) (hl : InverseChartsSmooth B)
    (μ : Beltrami R.surface) (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) (v : ℂ) :
    μ.value (B.chart i) (B.coord i z) (fderiv ℝ (B.coord i) z v) =
      fderiv ℝ (B.coord i) z ((markedBeltrami B R hc hl μ).v i z * starRingEnd ℂ v) :=
  coeff_eval B R hc hl μ i z hz v

private def localField (Y : MarkingField A) (i : ι) (z : ℂ) : ℂ :=
  backD B i z (Y.value (B.chart i) (B.coord i z))

private lemma field_coord (hl : InverseChartsSmooth B)
    (Y : MarkingField A) (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) :
    fderiv ℝ (B.coord i) z (localField B Y i z) = Y.value (B.chart i) (B.coord i z) :=
  backD_right B hl i z hz _

private def coordField (hl : InverseChartsSmooth B) (Y : MarkingField A) :
    TangentField j where
  v := localField B Y
  smooth i z hz := (backD_smooth B hl i z hz).clm_apply
    ((Y.smooth (B.chart i)).contDiffAt.comp z (B.smooth i z hz))
  law i k x hi hk := by
    have hi' := (j.e i).map_source hi
    have hk' := (j.e k).map_source hk
    have hp := (coord_point B i _ hi').trans ((j.e i).left_inv hi)
    have hmem : A.point (B.chart i) (B.coord i (j.e i x)) ∈ (A.chart (B.chart k)).source := by
      rw [hp]
      exact B.sub k x hk
    apply coordD_inj B hl k _ hk'
    rw [← coordD_change B i k x hi hk,field_coord B hl Y _ _ hi',Y.glue _ _ _ hmem,
      field_coord B hl Y _ _ hk',ParallelCover.cross,hp,B.coord_at k x hk]

/-- Naturality of the Lie derivative of the complex structure on the
first coordinate vector. Both second derivatives of the chart cancel
by symmetry of its real Hessian. -/
private lemma structure_rate {g Y W : ℂ → ℂ} {S : ℂ → ℂ →L[ℝ] ℂ} {z : ℂ}
    (hg : ContDiffAt ℝ ∞ g z)
    (hS : DifferentiableAt ℝ S (g z))
    (hY : DifferentiableAt ℝ Y (g z))
    (hW : DifferentiableAt ℝ W z)
    (hc : ∀ᶠ w in 𝓝 z, ∀ v, S (g w) (fderiv ℝ g w v) = fderiv ℝ g w (I * v))
    (hw : ∀ᶠ w in 𝓝 z, fderiv ℝ g w (W w) = Y (g w)) :
    fderiv ℝ S (g z) (Y (g z)) (fderiv ℝ g z 1) +
      S (g z) (fderiv ℝ Y (g z) (fderiv ℝ g z 1)) -
      fderiv ℝ Y (g z) (S (g z) (fderiv ℝ g z 1)) =
      fderiv ℝ g z (I * fderiv ℝ W z 1 - fderiv ℝ W z I) := by
  let T := fderiv ℝ g
  let H := fderiv ℝ T z
  have hg' := (hg.differentiableAt (by simp)).hasFDerivAt
  have hT : HasFDerivAt T H z :=
    ((hg.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have hTa (a : ℂ) : HasFDerivAt (fun w => T w a) (H.flip a) z :=
    (ContinuousLinearMap.apply ℝ ℂ a).hasFDerivAt.comp z hT
  have hp (w : ℂ) (h : ∀ v, S (g w) (T w v) = T w (I * v)) : S (g w) (T w 1) = T w I :=
    (h 1).trans (by rw [mul_one])
  have h₁ := (hS.hasFDerivAt.comp z hg').clm_apply (hTa 1)
  have eq₁ := h₁.unique ((hTa I).congr_of_eventuallyEq (hc.mono hp))
  have h₀ (a : ℂ) : S (g z) (H a 1) + fderiv ℝ S (g z) (T z a) (T z 1) = H a I :=
    DFunLike.congr_fun eq₁ a
  have eq₂ := (hY.hasFDerivAt.comp z hg').unique
    ((hT.clm_apply hW.hasFDerivAt).congr_of_eventuallyEq (hw.mono fun _ h => h.symm))
  have hy (a : ℂ) : fderiv ℝ Y (g z) (T z a) = T z (fderiv ℝ W z a) + H a (W z) :=
    DFunLike.congr_fun eq₂ a
  have hsym (a : ℂ) : H a (W z) = H (W z) a :=
    hg.isSymmSndFDerivAt (by simp) a (W z)
  have h₃ := eq_sub_of_add_eq' (h₀ (W z))
  change fderiv ℝ S (g z) (Y (g z)) (T z 1) + S (g z) (fderiv ℝ Y (g z) (T z 1)) -
      fderiv ℝ Y (g z) (S (g z) (T z 1)) = T z _
  rw [← hw.self_of_nhds,h₃,hp z hc.self_of_nhds,hy,hy,hsym 1,hsym I,
    map_add (S (g z)),hc.self_of_nhds,map_sub (T z)]
  abel

private lemma twiceI_bar {W : ℂ → ℂ} {z : ℂ} (hW : DifferentiableAt ℝ W z) :
    delBar (fun w => 2 * I * W w) z = I * fderiv ℝ W z 1 - fderiv ℝ W z I := by
  have h : HasFDerivAt (fun w => 2 * I * W w) ((2 * I) • fderiv ℝ W z) z :=
    hW.hasFDerivAt.const_smul (2 * I)
  unfold delBar
  rw [h.fderiv]
  simp only [smul_apply,smul_eq_mul]
  calc
    _ = I * fderiv ℝ W z 1 + (I * I) * fderiv ℝ W z I := by ring
    _ = _ := by rw [I_mul_I]; ring

private def fieldScale (c : ℂ) (T : TangentField j) : TangentField j where
  v i z := c * T.v i z
  smooth i z hz := contDiffAt_const.mul (T.smooth i z hz)
  law i k x hi hk := by rw [mul_left_comm,T.law i k x hi hk]

private theorem lie_on_marking (hc : CenterCompatible B R) (hl : InverseChartsSmooth B)
    (Y : MarkingField A) (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) :
    lieStructure R.surface Y (B.chart i) (B.coord i z) (fderiv ℝ (B.coord i) z 1) =
      fderiv ℝ (B.coord i) z (delBar ((fieldScale (2 * I) (coordField B hl Y)).v i) z) := by
  let W := (coordField B hl Y).v i
  have hw : DifferentiableAt ℝ W z :=
    ((coordField B hl Y).smooth i z hz).differentiableAt (by simp)
  have H := structure_rate (g := B.coord i) (S := R.surface.value (B.chart i))
    (Y := Y.value (B.chart i)) (B.smooth i z hz)
    ((R.surface.smooth _).differentiable (by simp) _)
    ((Y.smooth _).differentiable (by simp) _) hw
    (Filter.Eventually.mono ((j.e i).open_target.mem_nhds hz) (hc i))
    (Filter.Eventually.mono ((j.e i).open_target.mem_nhds hz) (field_coord B hl Y i))
  exact H.trans (congrArg _ (twiceI_bar hw).symm)

private def fieldSum (T U : TangentField j) : TangentField j where
  v i z := T.v i z + U.v i z
  smooth i z hz := (T.smooth i z hz).add (U.smooth i z hz)
  law i k x hi hk := by rw [mul_add,T.law i k x hi hk,U.law i k x hi hk]

private lemma bar_sum (T U : TangentField j) (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) :
    delBar ((fieldSum T U).v i) z = delBar (T.v i) z + delBar (U.v i) z := by
  have h := ((T.smooth i z hz).differentiableAt (by simp)).hasFDerivAt.fun_add
    ((U.smooth i z hz).differentiableAt (by simp)).hasFDerivAt
  simp only [fieldSum,delBar,h.fderiv,add_apply]
  ring

private lemma bar_scale (T : TangentField j) (r : ℝ)
    (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) :
    delBar ((fieldScale (r : ℂ) T).v i) z = r • delBar (T.v i) z := by
  have h : HasFDerivAt (fun w => (r : ℂ) * T.v i w) ((r : ℂ) • fderiv ℝ (T.v i) z) z :=
    ((T.smooth i z hz).differentiableAt (by simp)).hasFDerivAt.const_smul (r : ℂ)
  simp only [fieldScale,delBar,h.fderiv,smul_apply,smul_eq_mul,Complex.real_smul]
  ring

private lemma marking_exact (hc : CenterCompatible B R) (hl : InverseChartsSmooth B)
    (d : EndFields κ) (hd : d ∈ markingDirections R.surface) :
    ∃ T : TangentField j, ∀ i z, z ∈ (j.e i).target →
      d (B.chart i) (B.coord i z) (fderiv ℝ (B.coord i) z 1) =
        fderiv ℝ (B.coord i) z (delBar (T.v i) z) := by
  unfold markingDirections at hd
  induction hd using Submodule.span_induction with
  | mem d hd =>
    obtain ⟨Y,rfl⟩ := hd
    exact ⟨fieldScale (2 * I) (coordField B hl Y), lie_on_marking B R hc hl Y⟩
  | zero =>
    let T : TangentField j := ⟨fun _ _ => 0,fun _ _ _ => contDiffAt_const,
      fun _ _ _ _ _ => mul_zero _⟩
    refine ⟨T,fun i z _ => ?_⟩
    simp [T,delBar]
  | add f g _ _ hf hg =>
    obtain ⟨T,hT⟩ := hf
    obtain ⟨U,hU⟩ := hg
    refine ⟨fieldSum T U,fun i z hz => ?_⟩
    simp only [Pi.add_apply,add_apply,hT i z hz,hU i z hz,bar_sum T U i z hz,map_add]
  | smul r f _ hf =>
    obtain ⟨T,hT⟩ := hf
    refine ⟨fieldScale (r : ℂ) T,fun i z hz => ?_⟩
    simp only [Pi.smul_apply,smul_apply,hT i z hz,bar_scale T r i z hz,map_smul]

/-- Every change of real marking becomes an exact Dolbeault change of
the central Beltrami representative. The span in the real quotient
allows arbitrary finite linear combinations of marking fields. -/
theorem markedBeltrami_change (hc : CenterCompatible B R) (hl : InverseChartsSmooth B)
    {μ ν : Beltrami R.surface} (h : μ.tangent = ν.tangent) :
    RepChange (markedBeltrami B R hc hl μ) (markedBeltrami B R hc hl ν) := by
  have hm : ν.value - μ.value ∈ markingDirections R.surface :=
    (Submodule.Quotient.eq _).mp (congrArg Subtype.val h.symm)
  obtain ⟨T,hT⟩ := marking_exact B R hc hl _ hm
  refine ⟨T,fun i z hz => ?_⟩
  have ht (m : Beltrami R.surface) :
      m.value (B.chart i) (B.coord i z) (fderiv ℝ (B.coord i) z 1) =
        fderiv ℝ (B.coord i) z ((markedBeltrami B R hc hl m).v i z) := by
    rw [markedBeltrami_apply B R hc hl m i z hz,map_one,mul_one]
  have hu := hT i z hz
  simp only [Pi.sub_apply,sub_apply,ht,← map_sub] at hu
  exact eq_add_of_sub_eq' (coordD_inj B hl i z hz hu)

theorem markedBeltrami_class_eq (hc : CenterCompatible B R) (hl : InverseChartsSmooth B)
    {μ ν : Beltrami R.surface} (h : μ.tangent = ν.tangent) :
    classOf (markedBeltrami B R hc hl μ) = classOf (markedBeltrami B R hc hl ν) :=
  Quot.sound (markedBeltrami_change B R hc hl h)

/-- The real Teichmüller velocity in central complex coordinates. -/
def markedBaseMap (hc : CenterCompatible B R) (hl : InverseChartsSmooth B)
    (ξ : TeichTangent R.surface) : RealTangent j :=
  classOf (markedBeltrami B R hc hl ξ.property.choose)

theorem markedBaseMap_tangent (hc : CenterCompatible B R) (hl : InverseChartsSmooth B)
    (μ : Beltrami R.surface) :
    markedBaseMap B R hc hl μ.tangent = classOf (markedBeltrami B R hc hl μ) :=
  markedBeltrami_class_eq B R hc hl (Subtype.ext μ.tangent.property.choose_spec)

end ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
end
