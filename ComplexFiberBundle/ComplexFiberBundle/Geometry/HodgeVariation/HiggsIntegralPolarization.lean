import ComplexFiberBundle.Geometry.HodgeVariation.HiggsSobolevHamiltonian

noncomputable section

open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.HiggsHamiltonianDescent
open ComplexFiberBundle.Geometry.Energy.HiggsJets
open ComplexFiberBundle.Geometry.Energy.HiggsJets.QuadraticInvariant
open ComplexFiberBundle.Geometry.Energy.HiggsJets.QuadraticIntegral

open Set Metric MeasureTheory Filter
open scoped Topology ContDiff
open ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.Hilbert
open ComplexFiberBundle.Geometry.HodgeVariation.HiggsEquation
open ComplexFiberBundle.Geometry.HodgeVariation.HiggsHilbert
open ComplexFiberBundle.Geometry.HodgeVariation.QuadraticControl (reconstruct_in_disc)
open scoped Classical
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.Restriction


variable {X ι L : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}

variable {G Y : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
  [TopologicalSpace Y] [LieRing L] [LieAlgebra ℂ L] {n : ℕ} {C : GroupFrame G L n}
  {P : ComplexFiberBundle.Geometry.Energy.HiggsJets.Principal C j Y}

  (H : FixedPair P) {A : Type*} (U : AtlasPartition j A) (m : BeltramiRep j) (ξ : RealTangent j)

/-- The actual integral on arbitrary smooth configurations. The Higgs
coefficient need not solve the holomorphicity equation. -/
def integral (H : FixedPair P) (U : AtlasPartition j A) (m : BeltramiRep j)
    (v : smoothPairs P) : ℂ :=
  (1/4 : ℂ) * ((-2 * Complex.I) * atlasIntegral U
    (fun i z => killingForm ℂ L (field H v i z) (field H v i z) * m.v i z))

def density (m : BeltramiRep j) (a b : ι → ℂ → L) (i : ι) (z : ℂ) : ℂ :=
  killingForm ℂ L (a i z) (b i z) * m.v i z

theorem cut_integrable (p : Cut j) {f : ℂ → ℂ}
    (hf : ∀ z ∈ (j.e p.i).target, ContDiffAt ℝ ∞ f z) :
    Integrable (cutPlane p f) := by
  obtain ⟨hk,hz,hd⟩ := cutPlane_regular p f hf
  have hh : Continuous (cutPlane p f) :=
    continuous_iff_continuousAt.mpr fun z => (hd z).continuousAt
  apply hh.integrable_of_hasCompactSupport
  exact hk.of_isClosed_subset isClosed_closure
    (closure_minimal (fun z h => by by_contra hn; exact h (hz z hn)) hk.isClosed)

theorem density_integrable (p : Cut j) {a b : ι → ℂ → L}
    (ha : a ∈ forms P.adjoint id) (hb : b ∈ forms P.adjoint id) :
    Integrable (cutPlane p (density m a b p.i)) := by
  apply cut_integrable
  intro z hz
  have h (f : ι → ℂ → L) (hf : f ∈ forms P.adjoint id) :
      ContDiffAt ℝ ∞ (fun w => C.B.equivFun (f p.i w)) z := by
    apply contDiffAt_pi.mpr
    intro k
    exact hf.2.1 p.i z hz (C.B.coord k)
  have t := (((killing C).restrictScalars ℝ).contDiff.contDiffAt.comp z (h a ha))
  have y := ((ContinuousLinearMap.restrictScalarsL ℂ (Fin n → ℂ) ℂ ℝ ℝ).contDiff
    |>.contDiffAt.comp z t).clm_apply (h b hb)
  apply (y.mul (m.smooth p.i z hz)).congr_of_eventuallyEq
  exact Eventually.of_forall fun w =>
    congrArg (· * m.v p.i w) (killing_eval (C := C) (a p.i w) (b p.i w)).symm

theorem weighted_polynomial [CompactSpace X] (f g k : ι → ℂ → ℂ)
    (hf : ∀ p : Cut j, Integrable (cutPlane p (f p.i)))
    (hg : ∀ p : Cut j, Integrable (cutPlane p (g p.i)))
    (hk : ∀ p : Cut j, Integrable (cutPlane p (k p.i))) (a b : ℂ) :
    atlasIntegral U (fun i z => f i z + a * g i z + b * k i z) =
      atlasIntegral U f + a * atlasIntegral U g + b * atlasIntegral U k := by
  obtain ⟨s,_,hs⟩ := atlasIntegral_finite U
  rw [hs,hs f,hs g,hs k,Finset.mul_sum,Finset.mul_sum,
    ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  let p := U.p i
  rw [← integral_const_mul,← integral_const_mul,← integral_add' (hf p) ((hg p).const_mul a),
    ← integral_add ((hf p).add ((hg p).const_mul a)) ((hk p).const_mul b)]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro z
  by_cases hz : z ∈ (j.e (U.p i).i).target
  · simp only [cutPlane,Pi.add_apply,p,indicator_of_mem hz]
    ring
  · simp only [cutPlane,Pi.add_apply,p,indicator_of_notMem hz,mul_zero,zero_add]

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.Restriction
end

noncomputable section

open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.HiggsHamiltonianDescent
open ComplexFiberBundle.Geometry.Energy.HiggsJets
open ComplexFiberBundle.Geometry.Energy.HiggsJets.QuadraticInvariant
open ComplexFiberBundle.Geometry.Energy.HiggsJets.QuadraticIntegral

open Set Metric MeasureTheory Filter
open scoped Topology ContDiff
open ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.Hilbert
open ComplexFiberBundle.Geometry.HodgeVariation.HiggsEquation
open ComplexFiberBundle.Geometry.HodgeVariation.HiggsHilbert
open ComplexFiberBundle.Geometry.HodgeVariation.QuadraticControl (reconstruct_in_disc)
open scoped Classical
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.Restriction


variable {X ι L : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}

variable {G Y : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
  [TopologicalSpace Y] [LieRing L] [LieAlgebra ℂ L] {n : ℕ} {C : GroupFrame G L n}
  {P : ComplexFiberBundle.Geometry.Energy.HiggsJets.Principal C j Y}

  (H : FixedPair P) {A : Type*} (U : AtlasPartition j A) (m : BeltramiRep j) (ξ : RealTangent j)

theorem point_polarization (v : smoothPairs P) (t : ℂ) :
    density m (field H (t • v)) (field H (t • v)) =
    fun i z => density m H.phi H.phi i z +
      (2*t) * density m v.val.2 H.phi i z +
      t^2 * density m v.val.2 v.val.2 i z := by
  funext i z
  have he : killingForm ℂ L (H.phi i z) (v.val.2 i z) =
      killingForm ℂ L (v.val.2 i z) (H.phi i z) :=
    LinearMap.trace_mul_comm (R := ℂ) (LieAlgebra.ad ℂ L _) (LieAlgebra.ad ℂ L _)
  have hp : field H (t • v) i z = H.phi i z + t • v.val.2 i z := rfl
  simp only [density,hp,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
    smul_eq_mul,he]
  ring

variable [CompactSpace X] [T2Space X]

theorem chart_value {q : quadratic j} {a : ι → ℂ → L}
    (h : ∀ i z, q.val i z = killingForm ℂ L (a i z) (a i z))
    (hm : classOf m = ξ) :
    (1/4 : ℂ) * ((-2 * Complex.I) * atlasIntegral U (density m a a)) =
      quarterIntegral ξ q := by
  have he : density m a a = fun i z => q.val i z * m.v i z := by
    funext i z
    rw [h]
    rfl
  rw [he]
  exact congrArg ((1/4:ℂ) * ·)
    ((coordinateIndependenceAndDescent.{_,_,_,0,0} ξ m hm).1 m hm A U q)

theorem integral_solution (hm : classOf m = ξ) (S : CurveSolution P) :
    integral H U m (increment H S) = phiMu P ξ (Quot.mk _ S) := by
  unfold integral
  rw [increment_field]
  exact chart_value U m ξ (q := h2 S) (fun _ _ => rfl) hm

/-- The exact quadratic expansion of the original integral. The linear
term is holomorphic in the curve variable because the pair is closed.
No such claim is made about the quadratic remainder. -/
theorem polarization (hm : classOf m = ξ) (v : (linearPart H).ker) (t : ℂ) :
    integral H U m (t • v.val) =
      phiMu P ξ (Quot.mk _ (reference H)) +
      t * QuadraticIntegral.differential ξ H (Hilbert.tangent H v) +
      t^2 * ((1/4 : ℂ) * ((-2 * Complex.I) *
        atlasIntegral U (density m v.val.val.2 v.val.val.2))) := by
  let Q := QuadraticInvariant.mixed H (Hilbert.tangent H v)
  have h₁ : (-2 * Complex.I) * atlasIntegral U (density m H.phi H.phi) =
      functional ξ (h2 (reference H)) :=
    (coordinateIndependenceAndDescent.{_,_,_,0,0} ξ m hm).1 m hm A U (h2 (reference H))
  have h₂ : (-2 * Complex.I) * atlasIntegral U (density m v.val.val.2 H.phi) =
      functional ξ Q := by
    have he : density m v.val.val.2 H.phi = fun i z => Q.val i z * m.v i z := by
      funext i z
      exact congrArg (· * m.v i z) (mixed_mk (kernelEquiv H v) i z).symm
    rw [he]
    exact (coordinateIndependenceAndDescent.{_,_,_,0,0} ξ m hm).1 m hm A U Q
  have hΦ := form_iff_mem.mp H.form
  have hψ := v.val.property.2
  change (1/4 : ℂ) * ((-2 * Complex.I) *
    atlasIntegral U (density m (field H (t • v.val)) (field H (t • v.val)))) = _
  rw [point_polarization,weighted_polynomial U _ _ _ (fun p => density_integrable m p hΦ hΦ)
    (fun p => density_integrable m p hψ hΦ) (fun p => density_integrable m p hψ hψ),
    phiMu_mk,QuadraticIntegral.differential_eq,← h₁]
  change _ = _ + t * ((1/2 : ℂ) * functional ξ Q) + _
  rw [← h₂]
  ring

theorem integral_derivative (hm : classOf m = ξ) (v : (linearPart H).ker) :
    HasDerivAt (fun t : ℂ => integral H U m (t • v.val))
      (QuadraticIntegral.differential ξ H (Hilbert.tangent H v)) 0 := by
  let a := phiMu P ξ (Quot.mk _ (reference H))
  let b := QuadraticIntegral.differential ξ H (Hilbert.tangent H v)
  let c := (1/4 : ℂ) * ((-2 * Complex.I) *
        atlasIntegral U (density m v.val.val.2 v.val.val.2))
  have h : HasDerivAt (fun t : ℂ => a + t*b + t^2*c) b 0 := by
    simpa using! ((hasDerivAt_const (0:ℂ) a).add
      ((hasDerivAt_id' (0:ℂ)).mul_const b)).add
        (((hasDerivAt_id' (0:ℂ)).pow 2).mul_const c)
  exact h.congr_of_eventuallyEq (Eventually.of_forall (polarization H U m ξ hm v))

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.Restriction
end
