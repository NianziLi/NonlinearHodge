import ComplexFiberBundle.Geometry.Energy.HitchinWedgeVariation
import ComplexFiberBundle.Geometry.Energy.MarkedBeltramiCoordinates

noncomputable section
open Complex LieAlgebra Filter
open scoped Manifold ContDiff Topology ComplexConjugate
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open NzLean.VariationNonabelianHodgeStructure.HarmonicAdjointSwap
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift.HiggsData
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
open ComplexFiberBundle.Geometry.HodgeVariation.RotatedVerticalRepresentative
open ComplexFiberBundle.Geometry.HodgeVariation.FiberRotationOnHarmonicClasses
open ComplexFiberBundle.Geometry.HodgeVariation.PlanarDolbeault
open ComplexFiberBundle.Geometry.HodgeVariation.CurveStokes
open ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge
open ComplexFiberBundle.Geometry.HodgeVariation.ChernFrameTransfer
open ComplexFiberBundle.Geometry.HodgeVariation.ChernFrameTransfer.MovingReduction

namespace ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000

variable {X ι : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}
  {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
  {J : AdjointFrames j L} {P : HiggsData J} {D : PrincipalJet J}

open ComplexFiberBundle.Geometry.HodgeVariation.MarkedHolonomyTangent
open ComplexFiberBundle.Geometry.HodgeVariation.ParallelConnectionVariation
open ComplexFiberBundle.Geometry.HodgeVariation.SemiharmonicLiftFlatClass
open ComplexFiberBundle.Geometry.HodgeVariation.SemiharmonicLiftFlatClass.ReducedSurface

variable {p : X} {κ : Type*} {A : ParallelCover X p κ}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [ChartedSpace V G] [LieGroup 𝓘(ℂ,V) ∞ G]
  {F : ℝ → Transport X G} {K : CompactForm V G} {C : HitchinConnection P D}
  (B : Frames V A (F 0) (ofHitchin C)) (W : HiggsCurve V A F)
  {R : ReducedSurface V A (F 0) K} (H : MetricJet.Germ P)

/-- The central Higgs frame and the moving metric and Chern coefficients
in that same frame. No infinitesimal equation or primitive is stipulated. -/
structure Describes : Prop where
  higgs : ∀ i z, z ∈ (j.e i).target → ∀ v, B.eval (W.phi 0) i z v = v • P.H.a i z
  adjoint : ∀ i z, z ∈ (j.e i).target → ∀ᶠ t in 𝓝 0, ∀ u,
    B.e i z (W.dagger t (B.chart i) (B.coord i z) u) =
      H.Q t i z (P.dag i z (B.e i z u))
  chern : ∀ i z, z ∈ (j.e i).target → ∀ᶠ t in 𝓝 0, ∀ v,
    B.eval (W.chern t) i z v - B.eval (W.chern 0) i z v =
      splitCoeff (H.a t i z) (H.b t i z) v

/-- Ψ = (Φ − Φ*)/(2i) in central parallel frames. -/
def psi (k : κ) (x : ℂ) (t : ℝ) : ℂ →L[ℝ] V :=
  (complexScale V (2*I)⁻¹).comp
    ((W.phi t).coeff k x - (W.dagger t k x).comp ((W.phi t).coeff k x))

def field (i : ι) (z : ℂ) (t : ℝ) (v : ℂ) : L :=
  B.e i z (psi W (B.chart i) (B.coord i z) t (fderiv ℝ (B.coord i) z v))

def rotated (i : ι) (z : ℂ) (t : ℝ) (v : ℂ) : L :=
  B.e i z (psi W (B.chart i) (B.coord i z) t
    ((W.surface t).value (B.chart i) (B.coord i z) (fderiv ℝ (B.coord i) z v)))

def area (i : ι) (w : ℝ × ℂ) :=
  wedgeDensity (field B W i w.2 w.1) (rotated B W i w.2 w.1)

def energy (M : Partition j) (t : ℝ) : ℝ :=
  M.integral (fun i z => area B W i (t,z))

omit [IsTopologicalGroup G] [LieGroup 𝓘(ℂ,V) ∞ G] in
theorem field_center (h : Describes B W H) (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target)
    (v : ℂ) :
    field B W i z 0 v = splitCoeff (higgsPart P i z) (adjointPart P i z) v := by
  let k := B.chart i
  let x := B.coord i z
  let a := (W.phi 0).coeff k x (fderiv ℝ (B.coord i) z v)
  have e : B.e i z a = v • P.H.a i z := h.higgs i z hz v
  change B.e i z ((2 * I)⁻¹ • (a - W.dagger 0 (B.chart i) (B.coord i z) a)) = _
  rw [map_smul,map_sub,(h.adjoint i z hz).self_of_nhds a,(H.center i z hz).1,
    one_apply_eq_self,e]
  simp only [splitCoeff,higgsPart,adjointPart,higgsFactor,one_div,map_smulₛₗ,
    map_inv₀,map_mul,conj_I,map_ofNat,mul_neg,inv_neg,neg_smul,smul_neg,smul_add,
    smul_comm (2 * I)⁻¹ v,smul_comm (2 * I)⁻¹ (starRingEnd ℂ v),sub_eq_add_neg]

omit [FiniteDimensional ℝ V] in
theorem psi_deriv (hc : W.HitchinThrough R) (k : κ) (x : ℂ) :
    HasDerivAt (psi W k x) (W.aTr.coeff k x - (chernRate W hc).coeff k x) 0 := by
  have he : DifferentiableAt ℝ (psi W k x) 0 := by
    exact (differentiableAt_const (c := complexScale V (2 * I)⁻¹)).clm_comp
      ((W.phi_diff k x).sub ((W.dagger_diff k x).clm_comp (W.phi_diff k x)))
  refine he.hasDerivAt.congr_deriv ?_
  apply ContinuousLinearMap.ext
  intro v
  have h : HasDerivAt (fun t => psi W k x t v) (deriv (psi W k x) 0 v) 0 := by
    simpa using he.hasDerivAt.clm_apply (hasDerivAt_const (0:ℝ) v)
  have h' : HasDerivAt (fun t => (W.chern t).coeff k x v)
      ((chernRate W hc).coeff k x v) 0 := by
    simpa [chernRate,formRate] using (W.chern_diff k x).hasDerivAt.clm_apply (hasDerivAt_const (0:ℝ) v)
  rw [sub_apply]
  exact eq_sub_of_add_eq' ((h'.add h).unique (W.expression_derivative k x v))

omit [IsTopologicalGroup G] [LieGroup 𝓘(ℂ,V) ∞ G] in
theorem chern_deriv (hc : W.HitchinThrough R) (h : Describes B W H)
    (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) (v : ℂ) :
    B.eval (chernRate W hc) i z v = splitCoeff (H.da i z) (H.db i z) v := by
  let k := B.chart i
  let x := B.coord i z
  let y := fderiv ℝ (B.coord i) z v
  have h' : HasDerivAt (fun t => (W.chern t).coeff k x y)
      ((chernRate W hc).coeff k x y) 0 := by
    simpa [chernRate,formRate] using (W.chern_diff k x).hasDerivAt.clm_apply (hasDerivAt_const (0:ℝ) y)
  have hl : MetricJet.Rate
      (fun t => B.eval (W.chern t) i z v - B.eval (W.chern 0) i z v)
      (B.eval (chernRate W hc) i z v) := by
    intro l
    simp only [map_sub]
    exact ((row (B.e i z) l).hasFDerivAt.comp_hasDerivAt 0 h').sub_const _
  obtain ⟨_,ha,hb⟩ := H.rates i z hz
  apply MetricJet.Rate.unique hl
  have hd : MetricJet.Rate (fun t => splitCoeff (H.a t i z) (H.b t i z) v)
      (splitCoeff (H.da i z) (H.db i z) v) :=
    (ha.linear (v • LinearMap.id)).add (hb.linear (starRingEnd ℂ v • LinearMap.id))
  apply hd.congr
  filter_upwards [h.chern i z hz] with t ht
  exact ht v

theorem field_rate (hc : W.HitchinThrough R) (h : Describes B W H)
    (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) (v : ℂ) :
    B.e i z ((W.aTr.coeff (B.chart i) (B.coord i z) -
        (chernRate W hc).coeff (B.chart i) (B.coord i z)) (fderiv ℝ (B.coord i) z v)) =
      splitCoeff ((B.oneForm W.aTr).2.val i z - H.da i z)
        ((B.oneForm W.aTr).1.val i z - H.db i z) v := by
  rw [sub_apply, map_sub]
  change B.eval W.aTr i z v - B.eval (chernRate W hc) i z v = _
  rw [B.oneForm_apply W.aTr i z hz v, chern_deriv B W H hc h i z hz v]
  unfold splitCoeff
  simp only [smul_sub]
  abel


omit [IsTopologicalGroup G] [LieGroup 𝓘(ℂ,V) ∞ G] in
theorem rotated_center (hc : W.HitchinThrough R) (hj : CenterCompatible B R)
    (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) (v : ℂ) :
    rotated B W i z 0 v = field B W i z 0 (I * v) := by
  unfold rotated field
  rw [hc.center.1,hj i z hz v]

theorem area_deriv (hc : W.HitchinThrough R) (h : Describes B W H)
    (hj : CenterCompatible B R) (hl : InverseChartsSmooth B)
    (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) :
    let m := markedBeltrami B R hj hl (baseRate W hc)
    let a := B.oneForm W.aTr
    HasDerivAt (fun t => area B W i (t,z))
      ((-2 * I * (kill (P.H.a i z) (P.H.a i z) * m.v i z)).re +
       8 * (kill (higgsPart P i z) (a.1.val i z + P.dag i z (a.2.val i z) - H.symBar i z)).re) 0 := by
  let k := B.chart i
  let x := B.coord i z
  let y := fderiv ℝ (B.coord i) z
  let a := B.oneForm W.aTr
  let m := markedBeltrami B R hj hl (baseRate W hc)
  have eq : a.1.val i z + P.dag i z (a.2.val i z) - H.symBar i z =
      a.1.val i z - H.db i z + P.dag i z (a.2.val i z - H.da i z) := by
    rw [map_sub,MetricJet.Germ.symBar]
    abel
  dsimp only
  rw [eq]
  refine wedge_variation C i z hz _ _ _ (field B W i z) (rotated B W i z)
    (field_center B W H h i z hz) (rotated_center B W hc hj i z hz) ?_ ?_
  · intro v l
    rw [← field_rate B W H hc h i z hz v]
    have he := (psi_deriv W hc k x).clm_apply (hasDerivAt_const (0:ℝ) (y v))
    simp only [map_zero,add_zero] at he
    exact (row (B.e i z) l).hasFDerivAt.comp_hasDerivAt 0 he
  · intro v l
    have dy : HasDerivAt (fun t => (W.surface t).value k x (y v))
        (y (m.v i z * starRingEnd ℂ v)) 0 := by
      rw [show y (m.v i z * starRingEnd ℂ v) =
        (baseRate W hc).value k x (y v) from
          (markedBeltrami_apply B R hj hl (baseRate W hc) i z hz v).symm]
      simpa [baseRate] using (W.surface_diff k x).hasDerivAt.clm_apply
        (hasDerivAt_const (0:ℝ) (y v))
    have he := (psi_deriv W hc k x).clm_apply dy
    rw [hc.center.1,show R.surface.value k x (y v) = y (I*v) from hj i z hz v] at he
    rw [← field_rate B W H hc h i z hz (I*v)]
    unfold field
    rw [← map_add]
    exact (row (B.e i z) l).hasFDerivAt.comp_hasDerivAt 0 he

omit [IsTopologicalGroup G] [LieGroup 𝓘(ℂ,V) ∞ G] in
theorem area_smooth (hc : W.HitchinThrough R)
    (i : ι) (z : ℂ) (hz : z ∈ (j.e i).target) : ContDiffAt ℝ 1 (area B W i) (0,z) := by
  let k := B.chart i
  let x := B.coord i
  let e := fun w : ℝ × ℂ => (w.1,x w.2)
  let p : ℝ × ℂ := (0,z)
  have hx : ContDiffAt ℝ ∞ x z := B.smooth i z hz
  have he : ContDiffAt ℝ ∞ e p := contDiffAt_fst.prodMk (hx.comp p contDiffAt_snd)
  obtain ⟨hj,_,hf,hd⟩ := hc.smooth k (x z)
  have ht := hj.comp (f := e) p he
  have hp : ContDiffAt ℝ ∞ (fun w : ℝ × ℂ => psi W k (x w.2) w.1) p := by
    have h₁ := hf.comp (f := e) p he
    have h₂ := hd.comp (f := e) p he
    exact (contDiffAt_const (c := complexScale V (2 * I)⁻¹)).clm_comp
      (h₁.sub (h₂.clm_comp h₁))
  have hv (v : ℂ) : ContDiffAt ℝ ∞ (fun w : ℝ × ℂ => fderiv ℝ x w.2 v) p :=
    ((hx.fderiv_right (by simp)).comp p contDiffAt_snd).clm_apply contDiffAt_const
  have hL (l : L →ₗ[ℂ] ℂ) :
      ContDiffAt ℝ ∞ (fun w : ℝ × ℂ => row (B.e i w.2) l) p :=
    (B.smooth_e i z hz l).comp (f := Prod.snd) p contDiffAt_snd
  have h (v u : ℂ) : ContDiffAt ℝ ∞
      (fun w : ℝ × ℂ => kill (field B W i w.2 w.1 v) (rotated B W i w.2 w.1 u)) p := by
    rw [show (fun w : ℝ × ℂ => kill (field B W i w.2 w.1 v) (rotated B W i w.2 w.1 u)) = _
      from funext fun w => killing_expansion _ _]
    apply ContDiffAt.sum
    intro n _
    exact ((hL ((Module.finBasis ℂ L).coord n)).clm_apply (hp.clm_apply (hv v))).mul
      ((hL (LieModule.traceForm ℂ L L ((Module.finBasis ℂ L) n))).clm_apply (hp.clm_apply (ht.clm_apply (hv u))))
  exact ((Complex.reCLM.contDiff.contDiffAt).comp p
    ((contDiffAt_const (c := (-2:ℂ))).mul ((h 1 I).sub (h I 1)))).of_le (by simp)

end ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
end
