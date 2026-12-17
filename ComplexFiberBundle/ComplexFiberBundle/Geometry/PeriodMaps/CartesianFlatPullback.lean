import ComplexFiberBundle.Geometry.PeriodMaps.AnalyticCartesianHomeomorphism
import ComplexFiberBundle.Geometry.PeriodMaps.TransportDirectImageGerms

noncomputable section
open Filter Topology TopologicalSpace Set
open scoped ContDiff Manifold TensorProduct
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.HolomorphicConnections.TangentExtensionEvaluation
open NzLean.HolomorphicConnections.TangentExtensionEvaluation.GeometricLeray
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open NonlinearHodge.PaperGeometry NonlinearHodge.PaperGeometry.Submersion

namespace ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology

set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000

open MovingData LocalSheaf

variable {X Y S T : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace S] [TopologicalSpace T]

variable {E F D Z : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E S]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [ChartedSpace F T]
    [NormedAddCommGroup D] [NormedSpace ℂ D] [ChartedSpace D X]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] [ChartedSpace Z Y]
    {f : X → S} {h : Y → T} {e : Y → X} {g : T → S}
variable (q : PullSquare f h e g) (p : Products f) (r : Products h)
    (hg : ContMDiff 𝓘(ℂ,F) 𝓘(ℂ,E) ⊤ g)
    (i : Y ≃ₜ ChangedSpace f g) (hi : ∀ y, i y = toChanged q y)

/-- Fix the forward map by definition so that pullback computes on
representatives independently of the choice of the inverse. -/
def compareHomeo : Y ≃ₜ ChangedSpace f g where
  toFun := toChanged q
  invFun := i.symm
  left_inv y := by rw [← hi,i.symm_apply_apply]
  right_inv z := by rw [← hi,i.apply_symm_apply]
  continuous_toFun := toChanged_continuous q
  continuous_invFun := i.symm.continuous

def latticeGerm (t : T) : lattice p (g t) → lattice r t :=
  liftGerm p.cont integerCoordinates integerCoordinates (AddMonoidHom.id ℤ)
    r.cont q.he q.hg q.comm (pullsIntegerGerms g q.hg) t

def flatGerm (t : T) : holomorphic E p (g t) → holomorphic F r t :=
  liftGerm p.cont (analyticCoordinates E) (analyticCoordinates F) (AddMonoidHom.id ℂ)
    r.cont q.he q.hg q.comm (analytic_pull E F g hg) t

/-- Integral pullback for an arbitrary topological pullback square. -/
def integralChange (t : T) : lattice p (g t) ≃ₗ[ℤ] lattice r t :=
  (latticeMap p q.hg t).trans (FamilyTransport.equiv (p.change q.hg) r
    integerGerms_local integerCoordinates integral_ring (compareHomeo q i hi) (fun _ => rfl) t)

theorem integralChange_apply (t : T) (x : lattice p (g t)) :
    integralChange q p r i hi t x = latticeGerm q p r t x := by
  erw [integralChange,LinearEquiv.trans_apply,latticeMap_apply]
  refine Quot.inductionOn x ?_
  rintro ⟨U,ht,u⟩
  exact Quot.inductionOn u (fun _ => rfl)

theorem integralChange_realizes :
    Realizes integerReg (inverse g (ZReg p)) (ZReg r) (integralChange q p r i hi) := by
  apply realize ring_Z (module_Z r) (good_Z r)
  intro t x
  exact (iota_regular p q.hg t x).trans
    (FamilyTransport.criterion (p.change q.hg) r integerGerms_local integerCoordinates
      integral_ring (compareHomeo q i hi) (fun _ => rfl) t _)

/-- Scalar extension on the flat factor, expressed using the specified total space. -/
def flatChange (t : T) :
    letI := (pullStalk E F g hg t).toAlgebra
    AnalyticStalk F t ⊗[AnalyticStalk E (g t)] holomorphic E p (g t)
      ≃ₗ[AnalyticStalk F t] holomorphic F r t :=
  letI := (pullStalk E F g hg t).toAlgebra
  (analyticMap E F p hg t).trans (FamilyTransport.equiv (p.change q.hg) r
    (analytic_local F) (analyticCoordinates F) analytic_ring
    (compareHomeo q i hi) (fun _ => rfl) t)

theorem flatChange_tmul (t : T) (b : AnalyticStalk F t) (x : holomorphic E p (g t)) :
    letI := (pullStalk E F g hg t).toAlgebra
    flatChange q p r hg i hi t (b ⊗ₜ[AnalyticStalk E (g t)] x) =
      b • flatGerm q p r hg t x := by
  let _ := (pullStalk E F g hg t).toAlgebra
  rw [flatChange,LinearEquiv.trans_apply,analyticMap_tmul,map_smul]
  apply congrArg (b • ·)
  refine Quot.inductionOn x ?_
  rintro ⟨U,ht,u⟩
  exact Quot.inductionOn u (fun _ => rfl)

theorem flatChange_realizes :
    letI : ∀ t : T, Algebra (AnalyticStalk E (g t)) (AnalyticStalk F t) := stalkAlg E F hg
    Realizes (OReg F) (targetReg E F p hg) (HReg F r) (flatChange q p r hg i hi) := by
  let _ : ∀ t : T, Algebra (AnalyticStalk E (g t)) (AnalyticStalk F t) := stalkAlg E F hg
  apply realize (ring_O F) (module_H F r) (good_H F r)
  intro t x
  exact (beta_regular E F p hg t x).trans
    (FamilyTransport.criterion (p.change q.hg) r (analytic_local F) (analyticCoordinates F)
      analytic_ring (compareHomeo q i hi) (fun _ => rfl) t _)

theorem flatGerm_coefficient (t : T) (x : lattice p (g t)) :
    flatGerm q p r hg t (coefficient E p (g t) x) =
      coefficient F r t (latticeGerm q p r t x) := by
  refine Quot.inductionOn x ?_
  rintro ⟨U,ht,u⟩
  exact Quot.inductionOn u (fun _ => rfl)

variable (hf : ContMDiff 𝓘(ℂ,D) 𝓘(ℂ,E) ⊤ f) (hh : ContMDiff 𝓘(ℂ,Z) 𝓘(ℂ,F) ⊤ h)
    (he : ContMDiff 𝓘(ℂ,Z) 𝓘(ℂ,D) ⊤ e)

theorem flatGerm_commutes (t : T) (x : holomorphic E p (g t)) :
    pullStructureGerm q hf hh he hg t (analyticToOxLinear E D hf p (g t) x) =
      analyticToOxLinear F Z hh r t (flatGerm q p r hg t x) := by
  refine Quot.inductionOn x ?_
  rintro ⟨U,ht,u⟩
  exact Quot.inductionOn u (fun _ => rfl)

theorem integralGerm_commutes (t : T) (x : lattice p (g t)) :
    pullStructureGerm q hf hh he hg t (mapIntToOx E D hf p (g t) x) =
      mapIntToOx F Z hh r t (latticeGerm q p r t x) := by
  refine Quot.inductionOn x ?_
  rintro ⟨U,ht,u⟩
  exact Quot.inductionOn u (fun _ => rfl)

theorem flatGerm_regular (t : T) (u : ∀ z, holomorphic E p (g z))
    (hu : inverse g (HReg E p) t u) :
    HReg F r t (fun z => flatGerm q p r hg z (u z)) :=
  image_lift p (analytic_local E) (analyticCoordinates E) r
    (analytic_local F) (analyticCoordinates F) q.he q.hg q.comm
    (AddMonoidHom.id ℂ) (analytic_pull E F g hg) t u hu

theorem pullStructureGerm_regular (t : T) (x : ∀ z, oxGerm E D hf (g z))
    (hx : inverse g (oxReg E D hf) t x) :
    oxReg F Z hh t (fun z => pullStructureGerm q hf hh he hg z (x z)) := by
  obtain ⟨u,⟨U,ht,a,hu⟩,hux⟩ := hx
  let v := fun z => pullStructureGerm q hf hh he hg z (u (g z))
  have hv : oxReg F Z hh t v := by
    refine ⟨along g q.hg U,ht,q.pullOne (PullSquare.ox D Z he) U a,?_⟩
    intro z hz
    exact congrArg (pullStructureGerm q hf hh he hg z) (hu (g z) hz)
  exact (good_ox F Z hh).congr
    (hux.mono (fun z hz => congrArg (pullStructureGerm q hf hh he hg z) hz)) hv

end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology
