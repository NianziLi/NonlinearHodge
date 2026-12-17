import ComplexFiberBundle.Geometry.PeriodMaps.FirstImageCoordinates
import ComplexFiberBundle.Geometry.PeriodMaps.TensorDiagram
import ComplexFiberBundle.Geometry.PeriodMaps.SquarePull

noncomputable section
open Filter Topology TopologicalSpace Set
open scoped Manifold TensorProduct
open NonlinearHodge.PaperGeometry.Submersion
open NzLean.HolomorphicConnections.TangentExtensionEvaluation
open NzLean.HolomorphicConnections.TangentExtensionEvaluation.GeometricLeray
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
namespace ComplexFiberBundle.Geometry.PeriodMaps.DirectImage
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 250000

variable {S X T : Type} [TopologicalSpace S] [TopologicalSpace X] [TopologicalSpace T]
  {f : X → S} {g : T → S}
  (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E S]
  (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F] [ChartedSpace F T]

open TensorProduct

variable (p : Products f)

def coefficient (s : S) : lattice p s → holomorphic E p s :=
  liftGerm p.cont integerCoordinates (analyticCoordinates E) (Int.castRingHom ℂ).toAddMonoidHom
    p.cont (e := id) continuous_id (g := id) continuous_id (fun _ => rfl) (analytic_int E S) s

def integralPull (hg : Continuous g) (t : T) :
    lattice p (g t) → lattice (p.change hg) t :=
  liftGerm p.cont integerCoordinates integerCoordinates (AddMonoidHom.id ℤ)
    (p.change hg).cont (continuous_second f g) hg cartesian (pullsIntegerGerms g hg) t

def analyticPull (hg : ContMDiff 𝓘(ℂ,F) 𝓘(ℂ,E) ⊤ g) (t : T) :
    holomorphic E p (g t) → holomorphic F (p.change hg.continuous) t :=
  liftGerm p.cont (analyticCoordinates E) (analyticCoordinates F) (AddMonoidHom.id ℂ)
    (p.change hg.continuous).cont (continuous_second f g) hg.continuous cartesian
    (analytic_pull E F g hg) t

def scalarMap (s : S) :
    AnalyticStalk E s ⊗[ℤ] lattice p s ≃ₗ[AnalyticStalk E s] holomorphic E p s :=
  TensorDiagram.eta (zChart p s) (oChart E p s)

def latticeMap (hg : Continuous g) (t : T) :
    lattice p (g t) ≃ₗ[ℤ] lattice (p.change hg) t :=
  TensorDiagram.iota (zChart p (g t)) (zChart (p.change hg) t)

def analyticMap (hg : ContMDiff 𝓘(ℂ,F) 𝓘(ℂ,E) ⊤ g) (t : T) :
    letI := (pullStalk E F g hg t).toAlgebra
    AnalyticStalk F t ⊗[AnalyticStalk E (g t)] holomorphic E p (g t)
      ≃ₗ[AnalyticStalk F t] holomorphic F (p.change hg.continuous) t :=
  letI := (pullStalk E F g hg t).toAlgebra
  TensorDiagram.beta (oChart E p (g t)) (oChart F (p.change hg.continuous) t)

theorem change_over (hg : Continuous g) (t : T) :
    OverChart (second f g) g (p.chart (g t)) ((p.change hg).chart t) := by
  intro u hu hv z
  rfl

theorem scalarMap_tmul (s : S) (a : AnalyticStalk E s) (x : lattice p s) :
    scalarMap E p s (a ⊗ₜ[ℤ] x) = a • coefficient E p s x := by
  rw [scalarMap,TensorDiagram.eta_tmul,oChart_symm]
  apply congrArg (fun y : holomorphic E p s => a • y)
  have h := toContinuousGerm_pull p.cont integerCoordinates (analyticCoordinates E)
    (e := id) continuous_id (g := id) continuous_id (fun _ => rfl)
    (Int.castRingHom ℂ).toAddMonoidHom (analytic_int E S) p.cont
    (p.chart s) (p.chart s) (fun _ _ _ _ => rfl) (zChart p s x)
  have he : x = chartsToStalk p integerGerms_local integerCoordinates s (zChart p s x) :=
    ((zChart p s).symm_apply_apply x).symm.trans (zChart_symm p s _)
  exact h.symm.trans (congrArg (coefficient E p s) he.symm)

theorem latticeMap_apply (hg : Continuous g) (t : T) (x : lattice p (g t)) :
    latticeMap p hg t x = integralPull p hg t x := by
  erw [latticeMap,TensorDiagram.iota_apply g hg t,zChart_symm]
  have h := toContinuousGerm_pull p.cont integerCoordinates integerCoordinates
    (continuous_second f g) hg cartesian (AddMonoidHom.id ℤ) (pullsIntegerGerms g hg)
    (p.change hg).cont (p.chart (g t)) ((p.change hg).chart t) (change_over p hg t)
    (zChart p (g t) x)
  have he : x = chartsToStalk p integerGerms_local integerCoordinates (g t) (zChart p (g t) x) :=
    ((zChart p (g t)).symm_apply_apply x).symm.trans (zChart_symm p (g t) _)
  exact h.symm.trans (congrArg (integralPull p hg t) he.symm)

theorem analyticMap_tmul (hg : ContMDiff 𝓘(ℂ,F) 𝓘(ℂ,E) ⊤ g) (t : T)
    (a : AnalyticStalk F t) (x : holomorphic E p (g t)) :
    letI := (pullStalk E F g hg t).toAlgebra
    analyticMap E F p hg t (a ⊗ₜ[AnalyticStalk E (g t)] x) =
      a • analyticPull E F p hg t x := by
  let _ := (pullStalk E F g hg t).toAlgebra
  erw [analyticMap,TensorDiagram.beta_tmul g hg t,oChart_symm]
  apply congrArg (fun y : holomorphic F (p.change hg.continuous) t => a • y)
  have h := toContinuousGerm_pull p.cont (analyticCoordinates E) (analyticCoordinates F)
    (continuous_second f g) hg.continuous cartesian (AddMonoidHom.id ℂ) (analytic_pull E F g hg)
    (p.change hg.continuous).cont (p.chart (g t)) ((p.change hg.continuous).chart t)
    (change_over p hg.continuous t) (oChart E p (g t) x)
  have he : x = chartsToStalk p (analytic_local E) (analyticCoordinates E)
      (g t) (oChart E p (g t) x) :=
    ((oChart E p (g t)).symm_apply_apply x).symm.trans (oChart_symm E p (g t) _)
  exact h.symm.trans (congrArg (analyticPull E F p hg t) he.symm)

theorem stalk_square (hg : ContMDiff 𝓘(ℂ,F) 𝓘(ℂ,E) ⊤ g) (t : T) :
    letI := (pullStalk E F g hg t).toAlgebra
    ∀ u : AnalyticStalk F t ⊗[AnalyticStalk E (g t)]
        (AnalyticStalk E (g t) ⊗[ℤ] lattice p (g t)),
      analyticMap E F p hg t ((scalarMap E p (g t)).baseChange _ _ _ _ u) =
        scalarMap F (p.change hg.continuous) t
          ((latticeMap p hg.continuous t).baseChange ℤ _ _ _
            (AlgebraTensorModule.cancelBaseChange ℤ (AnalyticStalk E (g t))
              (AnalyticStalk F t) (AnalyticStalk F t) (lattice p (g t)) u)) := by
  let _ := (pullStalk E F g hg t).toAlgebra
  exact TensorDiagram.commutes (zChart p (g t)) (oChart E p (g t))
    (zChart (p.change hg.continuous) t) (oChart F (p.change hg.continuous) t)

end ComplexFiberBundle.Geometry.PeriodMaps.DirectImage
end
