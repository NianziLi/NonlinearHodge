import ComplexFiberBundle.Geometry.HodgeVariation.HiggsVerticalRepresentative
import ComplexFiberBundle.Geometry.HodgeVariation.DiscPointReconstruction
import ComplexFiberBundle.Geometry.HodgeVariation.HiggsHilbertEvaluation

noncomputable section

open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.HiggsHamiltonianDescent
open ComplexFiberBundle.Geometry.Energy.HiggsJets
open ComplexFiberBundle.Geometry.Energy.HiggsJets.QuadraticInvariant
open ComplexFiberBundle.Geometry.Energy.HiggsJets.QuadraticIntegral

open Set Metric LieAlgebra
open ComplexFiberBundle.Geometry.HodgeVariation.HiggsEquation
open ComplexFiberBundle.Geometry.HodgeVariation.HiggsHilbert
open ComplexFiberBundle.Geometry.HodgeVariation.QuadraticControl (reconstruct_in_disc)
open scoped Classical
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.Hilbert

set_option maxHeartbeats 2400000

variable {X ι L : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}

structure Samples (j : CurveAtlas X ι) where
  i : ι
  a : ℂ
  r : ℝ
  pos : 0 < r
  inside : ball a r ⊆ (j.e i).target
  points : Finset (ball a r)
  recover : (↥points → ℂ) →ₗ[ℂ] (quadratic j)
  left : ∀ Q : quadratic j, recover (fun z => Q.val i z.val.val) = Q

section
variable [T2Space X] [CompactSpace X]

theorem samples_exist [ConnectedSpace X] (j : CurveAtlas X ι) : Nonempty (Samples j) := by
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  obtain ⟨i,hi⟩ := j.cover x
  obtain ⟨r,hr,he⟩ := Metric.mem_nhds_iff.mp
    ((j.e i).open_target.mem_nhds ((j.e i).map_source hi))
  obtain ⟨s,R,hR⟩ := reconstruct_in_disc j i (j.e i x) r hr he
  exact ⟨⟨i,j.e i x,r,hr,he,s,R,hR⟩⟩

def Samples.integrate (D : Samples j) (ξ : RealTangent j) : (↥D.points → ℂ) →L[ℂ] ℂ :=
  ((functional ξ).comp D.recover).toContinuousLinearMap

theorem Samples.integrate_eval (D : Samples j) (ξ : RealTangent j) (Q : quadratic j) :
    D.integrate ξ (fun z => Q.val D.i z.val.val) = functional ξ Q := by
  change functional ξ (D.recover _) = _
  rw [D.left]
end

variable {G Y : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
  [TopologicalSpace Y] [LieRing L] [LieAlgebra ℂ L] {n : ℕ} {C : GroupFrame G L n}
  {P : ComplexFiberBundle.Geometry.Energy.HiggsJets.Principal C j Y}
/-- A parameter for the proof which has the concrete W²,² evaluation
system as an instance. It records no statement about the Hamiltonian. -/
structure Evaluations (P : ComplexFiberBundle.Geometry.Energy.HiggsJets.Principal C j Y)
    (V : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V] where
  incl : smoothPairs P →ₗ[ℂ] V
  ev : ι → ℂ → V →L[ℂ] (Fin n → ℂ)
  eval : ∀ i z v, ev i z (incl v) = C.B.equivFun (v.val.2 i z)

def sobolev (P : ComplexFiberBundle.Geometry.Energy.HiggsJets.Principal C j Y)
    {s : Finset (Disc j)} (hs : Covers s) : Evaluations P (Space P s) :=
  ⟨embed P s,value P hs true,value_embed P hs true⟩

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  (H : FixedPair P) (T : Evaluations P V) (D : Samples j)


def killing (C : GroupFrame G L n) : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ) →L[ℂ] ℂ :=
  (LinearMap.toContinuousLinearMap.toLinearMap.comp
    ((killingForm ℂ L).comp C.B.equivFun.symm.toLinearMap
      C.B.equivFun.symm.toLinearMap)).toContinuousLinearMap

theorem killing_eval (a b : L) :
    killing C (C.B.equivFun a) (C.B.equivFun b) = killingForm ℂ L a b := by
  change killingForm ℂ L (C.B.equivFun.symm (C.B.equivFun a))
    (C.B.equivFun.symm (C.B.equivFun b)) = _
  rw [LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply]

def atPoint (i : ι) (z : ℂ) (u : V) : Fin n → ℂ :=
  C.B.equivFun (H.phi i z) + T.ev i z u

def sq (i : ι) (z : ℂ) (u : V) : ℂ :=
  killing C (atPoint H T i z u) (atPoint H T i z u)

theorem sq_embed (i : ι) (z : ℂ) (v : smoothPairs P) :
    sq H T i z (T.incl v) =
      killingForm ℂ L (field H v i z) (field H v i z) := by
  unfold sq atPoint
  rw [T.eval,← map_add,killing_eval]
  rfl

theorem sq_deriv (i : ι) (z : ℂ) (u : V) :
    DifferentiableAt ℂ (sq H T i z) u ∧
      ∀ v : V, fderiv ℂ (sq H T i z) u v =
        killing C (atPoint H T i z u) (T.ev i z v) +
        killing C (T.ev i z v) (atPoint H T i z u) := by
  have hd : HasFDerivAt (atPoint H T i z) (T.ev i z) u :=
    (T.ev i z).hasFDerivAt.const_add _
  have h := (killing C).hasFDerivAt_of_bilinear hd hd
  exact ⟨h.differentiableAt,fun v => DFunLike.congr_fun h.fderiv v⟩

theorem sq_deriv_embed (i : ι) (z : ℂ) (v : smoothPairs P) :
    fderiv ℂ (sq H T i z) 0 (T.incl v) =
      2 * killingForm ℂ L (v.val.2 i z) (H.phi i z) := by
  rw [(sq_deriv H T i z 0).2,atPoint,map_zero,add_zero,T.eval,
    killing_eval,killing_eval,two_mul]
  have h : killingForm ℂ L (H.phi i z) (v.val.2 i z) =
      killingForm ℂ L (v.val.2 i z) (H.phi i z) :=
    LinearMap.trace_mul_comm (R := ℂ) (LieAlgebra.ad ℂ L _) (LieAlgebra.ad ℂ L _)
  rw [h]

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.Hilbert
end
