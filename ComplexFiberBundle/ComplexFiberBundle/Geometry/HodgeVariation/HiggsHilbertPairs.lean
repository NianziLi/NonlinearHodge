import ComplexFiberBundle.Geometry.HodgeVariation.HiggsSobolevEvaluation


noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open ComplexFiberBundle.Geometry.HodgeVariation.HiggsEquation
open ComplexFiberBundle.Geometry.HodgeVariation.SobolevPoint
namespace ComplexFiberBundle.Geometry.HodgeVariation.HiggsHilbert
variable {X ι : Type*} [TopologicalSpace X] {j : CurveAtlas X ι}

open LieAlgebra
open ComplexFiberBundle.Geometry.Energy.HiggsJets
open ComplexFiberBundle.Geometry.Energy.HiggsJets.QuadraticInvariant
open Complex

variable {G L : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
  [LieRing L] [LieAlgebra ℂ L] {n : ℕ}
  {Y : Type*} [TopologicalSpace Y] {C : GroupFrame G L n} {P : Principal C j Y}


structure Disc (j : CurveAtlas X ι) where
  i : ι
  a : ℂ
  r : ℝ
  pos : 0 < r
  inside : closedBall a (2*r) ⊆ (j.e i).target

namespace Disc
variable (d : Disc j)

def inner : Set X := (j.e d.i).source ∩ j.e d.i ⁻¹' ball d.a d.r

lemma cover [CompactSpace X] (j : CurveAtlas X ι) :
    ∃ s : Finset (Disc j), ∀ x : X, ∃ d : s, x ∈ d.val.inner := by
  have hall : (Set.univ : Set X) ⊆ ⋃ d : Disc j, d.inner := by
    intro x _
    obtain ⟨i,hi⟩ := j.cover x
    obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
      ((j.e i).open_target.mem_nhds ((j.e i).map_source hi))
    let d : Disc j := ⟨i,j.e i x,r/2,half_pos hr,by rwa [show 2 * (r/2) = r by ring]⟩
    exact mem_iUnion.mpr ⟨d,hi,show j.e i x ∈ ball (j.e i x) (r/2) from mem_ball_self (half_pos hr)⟩
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover Disc.inner
    (fun d => (j.e d.i).isOpen_inter_preimage isOpen_ball) hall
  refine ⟨s,fun x => ?_⟩
  obtain ⟨d,hd,hx⟩ := mem_iUnion₂.mp (hs (mem_univ x))
  exact ⟨⟨d,hd⟩,hx⟩

end Disc

/-- The index false is β and true is ψ in the complex of adjoint forms. -/
def pairEntry (P : Principal C j Y) (b : Bool) :
    smoothPairs P →ₗ[ℂ] (ι → ℂ → L) :=
  if b then
    { toFun := fun v => v.val.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  else
    { toFun := fun v => v.val.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

def weight (b : Bool) : ℂ → ℂ := if b then id else star

theorem pair_form (b : Bool) (v : smoothPairs P) :
    pairEntry P b v ∈ forms P.adjoint (weight b) := by
  cases b
  · exact v.property.1
  · exact v.property.2

def localComponent (P : Principal C j Y) (d : Disc j) (b : Bool) (k : Fin n) :
    smoothPairs P →ₗ[ℂ] coefficients where
  toFun v := ⟨fun p => C.B.equivFun (pairEntry P b v d.i (squareMap d.a (2*d.r) p)) k,by
    intro p hp
    let ℓ := (LinearMap.proj k : (Fin n → ℂ) →ₗ[ℂ] ℂ).comp C.B.equivFun.toLinearMap
    have hc := (pair_form b v).2.1 d.i _ (d.inside
      (map_inside d.a (2*d.r) (by linarith [d.pos]) p hp)) ℓ
    exact (hc.of_le (show (2:ℕ∞ω) ≤ ∞ from by simp)).comp p (square_contDiff _ _).contDiffAt⟩
  map_add' v w := by
    apply Subtype.ext
    funext p
    let z := squareMap d.a (2*d.r) p
    change C.B.equivFun (pairEntry P b (v+w) d.i z) k = _
    rw [map_add,Pi.add_apply,Pi.add_apply,map_add]
    rfl
  map_smul' c v := by
    apply Subtype.ext
    funext p
    let z := squareMap d.a (2*d.r) p
    change C.B.equivFun (pairEntry P b (c • v) d.i z) k = _
    rw [map_smul,Pi.smul_apply,Pi.smul_apply,map_smul]
    rfl

abbrev Ambient (n : ℕ) (s : Finset (Disc j)) :=
  PiLp 2 (fun _ : ↥s × Bool => localSpace n)

def totalJet (P : Principal C j Y) (s : Finset (Disc j)) :
    smoothPairs P →ₗ[ℂ] Ambient n s :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : ↥s × Bool => localSpace n)).symm.toLinearMap.comp
    (LinearMap.pi fun t => (PiLp.continuousLinearEquiv 2 ℂ
      (fun _ : Fin n => ↥W22)).symm.toLinearMap.comp
        (LinearMap.pi fun k => smoothJet.comp (localComponent P t.1.val t.2 k)))

def Space (P : Principal C j Y) (s : Finset (Disc j)) : Submodule ℂ (Ambient n s) :=
  (totalJet P s).range.topologicalClosure

instance (P : Principal C j Y) (s : Finset (Disc j)) : CompleteSpace (Space P s) :=
  (totalJet P s).range.isClosed_topologicalClosure.completeSpace_coe

def embed (P : Principal C j Y) (s : Finset (Disc j)) : smoothPairs P →ₗ[ℂ] Space P s :=
  (Submodule.inclusion (totalJet P s).range.le_topologicalClosure).comp (totalJet P s).rangeRestrict

theorem dense_embed (P : Principal C j Y) (s : Finset (Disc j)) :
    DenseRange (embed P s) := by
  intro u
  have h : DenseRange (Submodule.inclusion (totalJet P s).range.le_topologicalClosure) :=
    (denseRange_inclusion_iff (s := ((totalJet P s).range : Set (Ambient n s)))
      subset_closure).mpr subset_rfl
  apply closure_mono _ (h u)
  rintro _ ⟨w,rfl⟩
  obtain ⟨v,rfl⟩ := LinearMap.range_eq_top.mp (totalJet P s).range_rangeRestrict w
  exact ⟨v,rfl⟩

def localEval (P : Principal C j Y) (s : Finset (Disc j)) (d : s) (b : Bool)
    (p : box) : Space P s →L[ℂ] (Fin n → ℂ) :=
  (evaluate n p).comp ((PiLp.proj 2 (fun _ : ↥s × Bool => localSpace n) (d,b)).comp
    (Space P s).subtypeL)

theorem localEval_embed (P : Principal C j Y) (s : Finset (Disc j)) (d : s) (b : Bool)
    (p : box) (v : smoothPairs P) :
    localEval P s d b p (embed P s v) =
      C.B.equivFun (pairEntry P b v d.val.i (squareMap d.val.a (2*d.val.r) p)) := by
  funext k
  exact representative_smooth (localComponent P d.val b k v) p

def transfer (P : Principal C j Y) (b : Bool) (i k : ι) (x : X) :
    (Fin n → ℂ) →L[ℂ] (Fin n → ℂ) :=
  (weight b (j.jac i k x)) •
    ((C.B.equivFun.toLinearMap.comp (P.adjoint.g i k x).toLinearMap).comp
      C.B.equivFun.symm.toLinearMap).toContinuousLinearMap

theorem transfer_apply (P : Principal C j Y) (b : Bool) (i k : ι) (x : X) (v : L) :
    transfer P b i k x (C.B.equivFun v) =
      C.B.equivFun (weight b (j.jac i k x) • P.adjoint.g i k x v) := by
  change (weight b (j.jac i k x)) • C.B.equivFun (P.adjoint.g i k x (C.B.equivFun.symm (C.B.equivFun v))) = _
  rw [LinearEquiv.symm_apply_apply,map_smul]

end ComplexFiberBundle.Geometry.HodgeVariation.HiggsHilbert
end
