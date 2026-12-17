import ComplexFiberBundle.Geometry.HodgeVariation.PeriodBasisColumns

noncomputable section
open Filter NonlinearHodge.PaperGeometry.PeriodCoordinates
open scoped Manifold ContDiff Topology BigOperators

namespace NzLean.VariationNonabelianHodgeStructure.PeriodCharts

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {k : ℕ}

namespace Normalization

def invert (A : D k →L[ℂ] D k) : D k ≃L[ℂ] D k := by
  classical
  exact if h : IsUnit A then (ContinuousLinearEquiv.ofUnit h.unit).symm
    else ContinuousLinearEquiv.refl ℂ _

theorem invert_eq (A : D k →L[ℂ] D k) (h : IsUnit A) :
    (invert A).toContinuousLinearMap = Ring.inverse A ∧
    (invert A).symm.toContinuousLinearMap = A := by
  rw [invert,dite_eq_left h]
  constructor
  · exact (Ring.inverse_unit h.unit).symm
  · rfl

def normalized (M : Full k) (e : Order k) (B : D k ≃L[ℂ] D k) :
    MarkedPeriodMatrix k :=
  fun i j => B (fun l => M l (e.symm (.inl j))) i

theorem block_identity (M : Full k) (e : Order k) (B : D k ≃L[ℂ] D k)
    (hb : B.symm.toContinuousLinearMap = lastBlock M e) (x : H k) :
    B (M.mulVec x) =
      Matrix.mulVec (normalized M e B) (fun j => x (e.symm (.inl j))) +
        (fun j => x (e.symm (.inr j))) := by
  let v : Fin (k+k) → D k := fun j i => M i j
  let a : D k := fun j => x (e.symm (.inl j))
  let b : D k := fun j => x (e.symm (.inr j))
  have hm : M.mulVec x =
      (∑ j, a j • v (e.symm (.inl j))) + lastBlock M e b := by
    rw [mulVec_sum,← e.symm.sum_comp (fun j => x j • v j),Fintype.sum_sum_type]
    rfl
  have hr : B (lastBlock M e b) = b := by
    rw [← hb]
    exact B.apply_symm_apply b
  rw [hm,map_add,hr,map_sum]
  simp only [map_smul]
  exact congrArg (fun z => z + b) (mulVec_sum (normalized M e B) a).symm

theorem imaginary_invertible (M : Full k) (e : Order k) (B : D k ≃L[ℂ] D k)
    (π : MarkedPeriodMatrix k)
    (h : ∀ x : H k, B (M.mulVec x) =
      Matrix.mulVec π (fun j => x (e.symm (.inl j))) +
        (fun j => x (e.symm (.inr j))))
    (real : Function.Surjective (fun x : RVec k => M.mulVec (realIn k x))) :
    IsUnit (periodMatrixParts π).2 := by
  have hs : Function.Surjective (periodMatrixParts π).2 := by
    intro y
    let z : D k := fun i => Complex.I * (y i : ℂ)
    obtain ⟨x,hx⟩ := real (B.symm z)
    change M.mulVec _ = _ at hx
    have he := h (realIn k x)
    rw [hx,B.apply_symm_apply] at he
    refine ⟨fun j => x (e.symm (.inl j)),?_⟩
    funext i
    have he' := congrArg Complex.im (congrFun he.symm i)
    simpa [periodMatrixParts,matrixCoefficientPart,Matrix.mulVec,dotProduct,
      z,realIn,Complex.im_sum,Complex.mul_im] using he'
  exact ContinuousLinearMap.isUnit_iff_bijective.mpr
    ⟨(LinearMap.injective_iff_surjective (f := (periodMatrixParts π).2.toLinearMap)).mpr hs,hs⟩

end Normalization
open Normalization

variable {E S : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace S] [ChartedSpace E S]

/-- A single permutation puts a holomorphic family of real period
isomorphisms in the form (π,I) on an open neighbourhood. Both the
left complex change of frame and its inverse vary holomorphically. -/
theorem localMatrixNormalization
    {W : Set S} (hW : IsOpen W) {s : S} (hs : s ∈ W)
    (M : S → Matrix (Fin k) (Fin (k+k)) ℂ)
    (hol : ∀ t ∈ W, ∀ i j, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,ℂ) ⊤ (fun u => M u i j) t)
    (real : ∀ t ∈ W, Function.Bijective (fun x : RVec k => (M t).mulVec (realIn k x))) :
    ∃ (U : Set S) (e : Fin (k+k) ≃ Fin k ⊕ Fin k)
        (π : S → MarkedPeriodMatrix k) (B : S → D k ≃L[ℂ] D k),
      IsOpen U ∧ s ∈ U ∧ U ⊆ W ∧
      (∀ t ∈ U, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,MarkedPeriodMatrix k) ⊤ π t) ∧
      (∀ t ∈ U, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,D k →L[ℂ] D k) ⊤
        (fun u => (B u).toContinuousLinearMap) t) ∧
      (∀ t ∈ U, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,D k →L[ℂ] D k) ⊤
        (fun u => (B u).symm.toContinuousLinearMap) t) ∧
      (∀ t ∈ U, IsUnit (periodMatrixParts (π t)).2) ∧
      ∀ t ∈ U, ∀ x : H k, B t ((M t).mulVec x) =
        Matrix.mulVec (π t) (fun j => x (e.symm (.inl j))) +
          (fun j => x (e.symm (.inr j))) := by
  obtain ⟨e,he⟩ := basis_order (M s) (real s hs).2
  let A := fun t => lastBlock (M t) e
  have ha (t : S) (ht : t ∈ W) :
      ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,D k →L[ℂ] D k) ⊤ A t := by
    let cols : S → Fin k → D k := fun u j i => M u i (e.symm (.inr j))
    have hd : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,Fin k → D k) ⊤ cols t := by
      exact contMDiffAt_pi_module_iff.mpr fun j =>
        contMDiffAt_pi_module_iff.mpr fun i => hol t ht i _
    exact (block.contMDiff _).comp t hd
  have hunit : ∀ᶠ t in 𝓝 s, IsUnit (A t) :=
    (ha s hs).continuousAt.eventually (Units.isOpen.eventually_mem he)
  obtain ⟨U,hU,hopen,hUs⟩ := mem_nhds_iff.mp
    (inter_mem (hW.mem_nhds hs) (show {t | IsUnit (A t)} ∈ 𝓝 s from hunit))
  have hw : U ⊆ W := fun _ h => (hU h).1
  let B t := invert (A t)
  let π t := normalized (M t) e (B t)
  have hb (t : S) (ht : t ∈ U) :
      ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,D k →L[ℂ] D k) ⊤
        (fun u => (B u).toContinuousLinearMap) t := by
    have h₀ : IsUnit (A t) := (hU ht).2
    have hr : ContDiffAt ℂ ⊤ Ring.inverse (A t) := contDiffAt_ringInverse ℂ h₀.unit
    apply (hr.contMDiffAt.comp t (ha t (hw ht))).congr_of_eventuallyEq
    exact (hopen.eventually_mem ht).mono fun u hu => (invert_eq _ (hU hu).2).1
  have heq t (ht : t ∈ U) := block_identity (M t) e (B t) (invert_eq _ (hU ht).2).2
  refine ⟨U,e,π,B,hopen,hUs,hw,?_,hb,?_,?_,heq⟩
  · intro t ht
    apply contMDiffAt_pi_module_iff.mpr
    intro i
    apply contMDiffAt_pi_module_iff.mpr
    intro j
    have hc : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,D k) ⊤
        (fun u l => M u l (e.symm (.inl j))) t :=
      contMDiffAt_pi_module_iff.mpr fun l => hol t (hw ht) l _
    exact contMDiffAt_pi_module_iff.mp ((hb t ht).clm_apply hc) i
  · intro t ht
    apply (ha t (hw ht)).congr_of_eventuallyEq
    exact (hopen.eventually_mem ht).mono fun u hu => (invert_eq _ (hU hu).2).2
  · intro t ht
    exact imaginary_invertible _ e (B t) (π t) (heq t ht) (real t (hw ht)).2

end NzLean.VariationNonabelianHodgeStructure.PeriodCharts
