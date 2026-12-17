import ComplexFiberBundle.Geometry.HodgeVariation.DeckCoverTransport
import ComplexFiberBundle.Geometry.HodgeVariation.LocalZFrame

noncomputable section
open Filter Topology TopologicalSpace Set
open scoped ComplexConjugate
open ComplexFiberBundle.Geometry.PeriodMaps.SingularPath
open ComplexFiberBundle.Geometry.PeriodMaps.DirectImage
open ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod
open ComplexFiberBundle.Geometry.PeriodMaps.DirectImage.RealPeriod.Cohomology
open NzLean.HolomorphicConnections.TangentExtensionEvaluation
open NzLean.HolomorphicConnections.TangentExtensionEvaluation.GeometricLeray
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates

namespace ComplexFiberBundle.Geometry.PeriodMaps.Automorphic.DeckCover
open FlatPeriods.CechPeriod
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {Y C Γ S X : Type} [TopologicalSpace Y] [TopologicalSpace C]
  [Group Γ] [MulAction Γ C] [LocallyPathConnectedSpace Y] [SimplyConnectedSpace C]
  [TopologicalSpace S] [TopologicalSpace X] {f : X → S} {s : S}

/-- Coefficient inclusion on integral Čech classes of the model fiber. -/
theorem integralToComplex (Y : Type) [TopologicalSpace Y] :
    MapsCoeff (localCoeff Y ℤ) (complexCoeff Y) (Int.castRingHom ℂ).toAddMonoidHom := by
  rintro x u ⟨c,hc⟩
  exact ⟨c,hc.mono fun _ h => congrArg Int.cast h⟩

def integralClass (u : One Y ℤ) : TopOne Y :=
  (integralToComplex Y).mapHOne ⊤ u

omit [LocallyPathConnectedSpace Y] in
theorem integralClass_conj (u : One Y ℤ) : conjugation Y (integralClass u) = integralClass u := by
  refine Quot.inductionOn u ?_
  intro a
  let q := castRep a
  change cls _ ((conjugate _).mapCode q) = cls _ q
  apply cls_ext
  intro x y
  exact map_intCast (starRingEnd ℂ) (a.rep x y)

variable (P : DeckCover Y C Γ) (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
  [ChartedSpace E S] (p : Products f) (b : FamilyChart f s Y)

def realPeriod (u : One Y ℤ) (g : Γ) : ℝ := (P.period (integralClass u) g).re

theorem realPeriod_apply (u : One Y ℤ) (g : Γ) :
    P.period (integralClass u) g = P.realPeriod u g := by
  have he := P.period_conj (integralClass u) g
  rw [integralClass_conj] at he
  obtain ⟨r,hr⟩ := Complex.conj_eq_iff_real.mp he.symm
  simp [realPeriod,hr]

omit [LocallyPathConnectedSpace Y] in
theorem specialize_reference (t : S) (ht : t ∈ b.U) (n : lattice p t) :
    pull (IntegralFrame.homeo b t ht) (IntegralFrame.homeo b t ht).continuous
      (Flat.specialization E p t (coefficient E p t n)) =
      integralClass (IntegralFrame.coord p b t ht n) := by
  refine Quot.inductionOn n ?_
  rintro ⟨U,h,a⟩
  exact Quot.inductionOn a (fun _ => rfl)

theorem period_specialization (t : S) (ht : t ∈ b.U)
    [LocallyPathConnectedSpace (CurveFiber f t)] (n : lattice p t) :
    (P.transport (IntegralFrame.homeo b t ht)).period
      (Flat.specialization E p t (coefficient E p t n)) =
      fun g => (P.realPeriod (IntegralFrame.coord p b t ht n) g : ℂ) := by
  rw [period_transport,specialize_reference]
  exact funext (P.realPeriod_apply _)

theorem period_constant [∀ t, LocallyPathConnectedSpace (CurveFiber f t)]
    (t : S) (ht : t ∈ b.U) (d : ∀ y, lattice p y) (hd : ZReg p t d) :
    ∃ u : Γ → ℝ, ∀ᶠ y in 𝓝 t, ∀ hy : y ∈ b.U,
      (P.transport (IntegralFrame.homeo b y hy)).period
        (Flat.specialization E p y (coefficient E p y (d y))) = fun g => (u g : ℂ) := by
  refine ⟨P.realPeriod (IntegralFrame.coord p b t ht (d t)),?_⟩
  filter_upwards [(IntegralFrame.regular_iff p b t ht d).mp hd] with y hy
  intro h
  rw [period_specialization,hy h]

end ComplexFiberBundle.Geometry.PeriodMaps.Automorphic.DeckCover
end
