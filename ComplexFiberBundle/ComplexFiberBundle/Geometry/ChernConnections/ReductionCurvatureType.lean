import Batteries.Tactic.OpenPrivate
import ComplexFiberBundle.Geometry.ChernConnections.PrincipalChernData
import ComplexFiberBundle.Geometry.ChernConnections.ChernCouplingTypeOneOne

noncomputable section
open Set Filter
open scoped Topology ContDiff Manifold
open NonlinearHodge.PaperGeometry
open NzLean.RelativelyKahlerFibrations.Lemma426
open NzLean.RelativelyKahlerFibrations.DescendedCurvatureFormula
open NzLean.RelativelyKahlerFibrations.ChernCouplingTypeOneOne

namespace ComplexFiberBundle.Geometry.ChernConnections.Assoc423
open private horizontalImage curvature11 from ComplexFiberBundle.Geometry.ChernConnections.ChernCouplingTypeOneOne

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

variable {S H P Y X : ComplexManifold.{0}}
  [Group H.carrier] [MulAction H.carrier Y.carrier]
  {K J D R : Type}
  [NormedAddCommGroup K] [NormedSpace ℝ K]
  [Group J] [TopologicalSpace J] [ChartedSpace K J]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [TopologicalSpace R] [ChartedSpace D R]
  [IsManifold 𝓘(ℝ,D) ∞ R]
  {π : PrincipalAtlas ℂ S.model H.model P.model S.carrier H.carrier P.carrier}
  {C : CompactLieInclusion H.model K H.carrier J}
  {i : ReductionAtlas π C D R}
  {Q : AssociatedQuotient π Y.model X.model Y.carrier X.carrier}

def reducedF (AK : PrincipalConnection i.bundle) (r : R) (b c : S.model) : K :=
  horizontalCurvature AK r (AK.horizontal r b) (AK.horizontal r c)

theorem reducedF_J (A : PrincipalConnection π) (AK : PrincipalConnection i.bundle)
    (hA : IsUnitary i A AK) (r : R) (b c : S.model) :
    reducedF AK r (Complex.I • b) (Complex.I • c) = reducedF AK r b c := by
  have : IsManifold 𝓘(ℝ,P.model) ∞ P.carrier := Submersion.underlyingRealManifold
  have : IsManifold 𝓘(ℂ,P.model) ∞ P.carrier := IsManifold.of_le (n := ω) (by simp)
  let j := tangentD ℝ K H.model (fun k : J => C.hom k) 1
  have he := horizontalImage A AK i.inc (i.smooth.mdifferentiable (by simp))
    i.over j (fun p v => (hA p v).symm) r
  refine curvature11 A AK i.inc i.smooth j (fun p v => (hA p v).symm)
    C.realForm.1 r ?_ b c
  intro v
  rw [he, he, map_smul]

omit [IsManifold 𝓘(ℝ,D) ∞ R] in
private theorem reducedF_neg (AK : PrincipalConnection i.bundle) (r : R)
    (b c : S.model) : reducedF AK r b (-c) = -reducedF AK r b c := by
  have hneg (v : D) : connectionInChart AK r (-v) = - connectionInChart AK r v := by
    funext z
    simp only [connectionInChart, map_neg, Pi.neg_apply]
  simp only [reducedF, horizontalCurvature, AK.splits, map_neg, hneg, fderiv_neg,
    neg_apply, neg_sub_neg, neg_sub]

def component20 (F : S.model → S.model → Y.model) (b c : S.model) : Y.model :=
  (4 : ℂ)⁻¹ • ((F b c - F (Complex.I • b) (Complex.I • c)) -
    Complex.I • (F (Complex.I • b) c + F b (Complex.I • c)))

theorem pushedCurvature20 (A : PrincipalConnection π) (AK : PrincipalConnection i.bundle)
    (hA : IsUnitary i A AK) (r : R) (b c : S.model) (y : Y.carrier) :
    component20 (S := S) (Y := Y)
      (fun u v => tauK C Y (reducedF AK r u v) y) b c = 0 := by
  have hcross := reducedF_J A AK hA r b (Complex.I • c)
  rw [smul_smul, Complex.I_mul_I, neg_one_smul, reducedF_neg] at hcross
  rw [component20, reducedF_J A AK hA, ← hcross, map_neg, Pi.neg_apply, add_neg_cancel,
    sub_self, smul_zero, sub_zero, smul_zero]

def reducedForm (AK : PrincipalConnection i.bundle) (r : R) (z : D) : D →L[ℝ] K :=
  let ψ := (chartAt D r).symm
  (AK.form (ψ z)).comp (tangentD ℝ D D ψ z)

omit [IsManifold 𝓘(ℝ,D) ∞ R] in
private theorem smooth_reducedForm (AK : PrincipalConnection i.bundle) (r : R) :
    ContDiffAt ℝ ∞ (reducedForm AK r) ((chartAt D r) r) := by
  let x := (chartAt D r) r
  let g := fun z v : D => reducedForm AK r z v
  have hs : ContDiffAt ℝ ∞ (Function.uncurry g) (x,0) := AK.smoothForm r 0
  have h : ContDiffAt ℝ ∞ (fun z => fderiv ℝ (g z) 0) x :=
    hs.fderiv (g := fun _ => (0 : D)) contDiffAt_const (by simp)
  have he : (fun z => fderiv ℝ (g z) 0) = reducedForm AK r := by
    funext z
    exact (reducedForm AK r z).hasFDerivAt.fderiv
  rwa [he] at h

private theorem reducedForm_center (AK : PrincipalConnection i.bundle) (r : R) :
    reducedForm AK r ((chartAt D r) r) = AK.form r := by
  let e := chartAt D r
  have id : tangentD ℝ D D e.symm (e r) = ContinuousLinearMap.id ℝ D := by
    have he := mfderivWithin_range_extChartAt_symm (I := 𝓘(ℝ,D)) (x := r)
    rw [modelWithCornersSelf_coe, range_id, mfderivWithin_univ] at he
    exact he
  change (AK.form (e.symm (e r))).comp (tangentD ℝ D D e.symm (e r)) = _
  rw [id, e.left_inv (mem_chart_source D r)]
  rfl

def HorizontalGerm (AK : PrincipalConnection i.bundle) (r : R) (b : S.model)
    (V : D → D) : Prop :=
  let x := (chartAt D r) r
  V x = AK.horizontal r b ∧ ContDiffAt ℝ ∞ V x ∧
  ∀ᶠ z in 𝓝 x, reducedForm AK r z (V z) = 0

variable [FiniteDimensional ℝ K]

theorem exists_horizontalGerm (AK : PrincipalConnection i.bundle) (r : R) (b : S.model) :
    ∃ V, HorizontalGerm AK r b V := by
  have : CompleteSpace K := FiniteDimensional.completeSpace ℝ K
  let x := (chartAt D r) r
  let α := reducedForm AK r
  let F := tangentD ℝ K D (fun k : J => i.bundle.act (r,k)) 1
  let L := fun z => (α z).comp F
  have hL : L x = ContinuousLinearMap.id ℝ K := by
    change (reducedForm AK r ((chartAt D r) r)).comp F = _
    rw [reducedForm_center]
    exact ContinuousLinearMap.ext (AK.reproduces r)
  have hI : (L x).IsInvertible := by
    rw [hL]
    exact ⟨ContinuousLinearEquiv.refl ℝ K, rfl⟩
  have hα : ContDiffAt ℝ ∞ α x := smooth_reducedForm AK r
  have hℓ : ContDiffAt ℝ ∞ L x := hα.clm_comp contDiffAt_const
  have hinv : ContDiffAt ℝ ∞ (fun z => (L z).inverse) x :=
    hI.contDiffAt_map_inverse.comp x hℓ
  let u := AK.horizontal r b
  let V := fun z => u - F ((L z).inverse (α z u))
  refine ⟨V, ?_, ?_, ?_⟩
  · have hz : α x u = 0 := by
      change reducedForm AK r ((chartAt D r) r) u = 0
      rw [reducedForm_center]
      exact AK.kills r b
    change u - F ((L x).inverse (α x u)) = u
    rw [hz, map_zero, map_zero, sub_zero]
  · exact contDiffAt_const.sub
      (F.contDiff.contDiffAt.comp x (hinv.clm_apply (hα.clm_apply contDiffAt_const)))
  · filter_upwards [hℓ.continuousAt.tendsto.eventually hI.eventually_nhds] with z hz
    change α z (u - F ((L z).inverse (α z u))) = 0
    rw [map_sub]
    exact sub_eq_zero.mpr (hz.self_apply_inverse _).symm

omit [IsManifold 𝓘(ℝ,D) ∞ R] [FiniteDimensional ℝ K] in
private theorem horizontalVariation (AK : PrincipalConnection i.bundle)
    (r : R) {b : S.model} {V : D → D} (hv : HorizontalGerm AK r b V) (u : D) :
    let x := (chartAt D r) r
    reducedForm AK r x (fderiv ℝ V x u) =
      - fderiv ℝ (connectionInChart AK r (AK.horizontal r b)) x u := by
  let α := reducedForm AK r
  let x := (chartAt D r) r
  have ha : DifferentiableAt ℝ α x := (smooth_reducedForm AK r).differentiableAt (by simp)
  have hw : DifferentiableAt ℝ V x := hv.2.1.differentiableAt (by simp)
  have ht := ha.hasFDerivAt.clm_apply hw.hasFDerivAt
  have hz : HasFDerivAt (fun z => α z (V z)) (0 : D →L[ℝ] K) x :=
    (hasFDerivAt_const (𝕜 := ℝ) (0 : K) x).congr_of_eventuallyEq hv.2.2
  have he : α x (fderiv ℝ V x u) + fderiv ℝ α x u (V x) = 0 :=
    congrArg (fun l : D →L[ℝ] K => l u) (ht.unique hz)
  let ev := ContinuousLinearMap.apply ℝ K (V x)
  have hd : fderiv ℝ (connectionInChart AK r (V x)) x =
      ev.comp (fderiv ℝ α x) := (ev.hasFDerivAt.comp x ha.hasFDerivAt).fderiv
  change α x (fderiv ℝ V x u) = - fderiv ℝ (connectionInChart AK r (AK.horizontal r b)) x u
  have hc : V x = AK.horizontal r b := hv.1
  rw [← hc, hd]
  exact eq_neg_of_add_eq_zero_left he

omit [FiniteDimensional ℝ K] in
theorem horizontalBracket (AK : PrincipalConnection i.bundle)
    (r : R) {b c : S.model} {V W : D → D}
    (hv : HorizontalGerm AK r b V) (hw : HorizontalGerm AK r c W) :
    AK.form r (VectorField.lieBracket ℝ V W ((chartAt D r) r)) =
      - reducedF AK r b c := by
  let x := (chartAt D r) r
  have hvx : V x = AK.horizontal r b := hv.1
  have hwx : W x = AK.horizontal r c := hw.1
  change AK.form r (fderiv ℝ W x (V x) - fderiv ℝ V x (W x)) = _
  rw [← reducedForm_center, map_sub, horizontalVariation AK r hw, horizontalVariation AK r hv,
    hvx, hwx]
  simp only [reducedF, horizontalCurvature, AK.splits]
  abel

def liftedGerm (AK : PrincipalConnection i.bundle) (r : R) (b : S.model) : D → D :=
  Classical.choose (exists_horizontalGerm AK r b)

def associatedBracket (AK : PrincipalConnection i.bundle) (r : R)
    (y : Y.carrier) (b c : S.model) : Y.model :=
  tangentD ℝ K Y.model (fun k : J => C.hom k • y) 1
    (AK.form r (VectorField.lieBracket ℝ (liftedGerm AK r b) (liftedGerm AK r c)
      ((chartAt D r) r)))

theorem associatedBracket_eq (AK : PrincipalConnection i.bundle) (r : R)
    (y : Y.carrier) (b c : S.model) :
    associatedBracket AK r y b c = tauK C Y (reducedF AK r b c) y := by
  unfold associatedBracket liftedGerm
  rw [horizontalBracket AK r (Classical.choose_spec (exists_horizontalGerm AK r b))
    (Classical.choose_spec (exists_horizontalGerm AK r c)), map_neg]
  rfl

theorem associatedCurvature20 (A : PrincipalConnection π) (AK : PrincipalConnection i.bundle)
    (hA : IsUnitary i A AK) (r : R) (b c : S.model) (y : Y.carrier) :
    component20 (S := S) (Y := Y) (associatedBracket AK r y) b c = 0 := by
  have he : associatedBracket AK r y = fun u v => tauK C Y (reducedF AK r u v) y :=
    funext fun u => funext fun v => associatedBracket_eq AK r y u v
  rw [he]
  exact pushedCurvature20 A AK hA r b c y

open private firstAxis secondAxis realChain horizontal_inclusion principal_axis
  principalSlice fiberSlice reduced_smooth
  from ComplexFiberBundle.Geometry.ChernConnections.EqualityOfInducedConnections

omit [IsManifold 𝓘(ℝ,D) ∞ R] [FiniteDimensional ℝ K] in
private theorem fundamentalImage
    (Q : AssociatedQuotient π Y.model X.model Y.carrier X.carrier)
    (i : ReductionAtlas π C D R) (r : R) (y : Y.carrier) (u : K) :
    productD ℝ D Y.model X.model (reducedMap Q i) r y
      (tangentD ℝ K D (fun k : J => i.bundle.act (r,k)) 1 u, 0) =
    tangentD ℂ Y.model X.model (fun z => Q.q (i.inc r,z)) y
      (tangentD ℝ K Y.model (fun k : J => C.hom k • y) 1 u) := by
  let a := fun k : J => i.bundle.act (r,k)
  let e := fun g : H.carrier => g • y
  let g := fun k : J => C.hom k • y
  let f := fun t : R => reducedMap Q i (t,y)
  let h := fun z : Y.carrier => Q.q (i.inc r,z)
  have ha : MDifferentiableAt 𝓘(ℝ,K) 𝓘(ℝ,D) a 1 :=
    (secondAxis ((i.bundle.regularAct (r,1)).mdifferentiableAt (by simp))).1
  have ha1 : a 1 = r := i.bundle.rightOne r
  have he : MDifferentiableAt 𝓘(ℂ,H.model) 𝓘(ℂ,Y.model) e (C.hom 1) :=
    (firstAxis (Q.actionHol (C.hom 1,y))).1
  have her : MDifferentiableAt 𝓘(ℝ,H.model) 𝓘(ℝ,Y.model) e (C.hom 1) := by
    have hh : HasMFDerivAt 𝓘(ℝ,H.model) 𝓘(ℝ,Y.model) e (C.hom 1)
        ((tangentD ℂ H.model Y.model e (C.hom 1)).restrictScalars ℝ) :=
      ⟨he.hasMFDerivAt.1, he.hasMFDerivAt.2.restrictScalars ℝ⟩
    exact hh.mdifferentiableAt
  have hg : MDifferentiableAt 𝓘(ℝ,K) 𝓘(ℝ,Y.model) g 1 :=
    her.comp 1 ((C.smooth 1).mdifferentiableAt (by simp))
  have hg1 : g 1 = y := by dsimp [g]; rw [map_one, one_smul]
  have hq := (reduced_smooth Q i (r,y)).mdifferentiableAt (by simp)
  have hf : MDifferentiableAt 𝓘(ℝ,D) 𝓘(ℝ,X.model) f (a 1) := by
    rw [ha1]
    exact (firstAxis hq).1
  have horbit : f ∘ a = h ∘ g := by
    funext k
    change Q.q (i.inc (i.bundle.act (r,k)),y) = Q.q (i.inc r,C.hom k • y)
    rw [i.intertwines]
    exact ((Q.orbits _ _ _ _).mpr ⟨C.hom k, rfl, rfl⟩).symm
  have hl : tangentD ℝ K X.model (f ∘ a) 1 u =
      tangentD ℝ D X.model f (a 1) (tangentD ℝ K D a 1 u) :=
    congrArg (fun l : K →L[ℝ] X.model => l u) (mfderiv_comp 1 hf ha)
  have hr := realChain (g := h) hg (fiberSlice Q (i.inc r) (g 1)) u
  rw [horbit, ha1] at hl
  rw [hg1] at hr
  exact ((firstAxis hq).2 _).trans (hl.symm.trans hr)

def verticalQuotient (Q : AssociatedQuotient π Y.model X.model Y.carrier X.carrier)
    (i : ReductionAtlas π C D R) (A : PrincipalConnection π) (r : R)
    (y : Y.carrier) (u : D) : X.model :=
  productD ℝ D Y.model X.model (reducedMap Q i) r y (u,0) -
    (show X.model from (associatedFamily Q A (Q.q (i.inc r,y))).val
      (tangentD ℝ D S.model i.bundle.proj r u))

omit [IsManifold 𝓘(ℝ,D) ∞ R] [FiniteDimensional ℝ K] in
theorem reductionLift (Q : AssociatedQuotient π Y.model X.model Y.carrier X.carrier)
    (A : PrincipalConnection π) (AK : PrincipalConnection i.bundle) (hA : IsUnitary i A AK)
    (r : R) (y : Y.carrier) (b : S.model) :
    productD ℝ D Y.model X.model (reducedMap Q i) r y (AK.horizontal r b,0) =
      (associatedFamily Q A (Q.q (i.inc r,y))).val b := by
  rw [principal_axis, horizontal_inclusion i A AK hA, associated_on]

omit [IsManifold 𝓘(ℝ,D) ∞ R] [FiniteDimensional ℝ K] in
theorem verticalQuotient_eq
    (Q : AssociatedQuotient π Y.model X.model Y.carrier X.carrier)
    (A : PrincipalConnection π) (AK : PrincipalConnection i.bundle) (hA : IsUnitary i A AK)
    (r : R) (y : Y.carrier) (u : D) :
    verticalQuotient Q i A r y u =
      tangentD ℂ Y.model X.model (fun z => Q.q (i.inc r,z)) y
        (tangentD ℝ K Y.model (fun k : J => C.hom k • y) 1 (AK.form r u)) := by
  let b := tangentD ℝ D S.model i.bundle.proj r u
  let w := tangentD ℝ K D (fun k : J => i.bundle.act (r,k)) 1 (AK.form r u)
  have hs : (u,(0:Y.model)) = (AK.horizontal r b,0) + (w,0) :=
    Prod.ext (AK.decompose r u).symm (add_zero _).symm
  unfold verticalQuotient
  rw [hs, map_add, reductionLift Q A AK hA]
  let a : X.model := (associatedFamily Q A (Q.q (i.inc r,y))).val b
  exact (add_sub_cancel_left a (productD ℝ D Y.model X.model (reducedMap Q i) r y (w,0))).trans
    (fundamentalImage Q i r y (AK.form r u))

omit [FiniteDimensional ℝ K] in
theorem verticalBracket_eq
    (Q : AssociatedQuotient π Y.model X.model Y.carrier X.carrier)
    (A : PrincipalConnection π) (AK : PrincipalConnection i.bundle) (hA : IsUnitary i A AK)
    (r : R) (y : Y.carrier) {b c : S.model} {V W : D → D}
    (hv : HorizontalGerm AK r b V) (hw : HorizontalGerm AK r c W) :
    verticalQuotient Q i A r y (VectorField.lieBracket ℝ V W ((chartAt D r) r)) =
      tangentD ℂ Y.model X.model (fun z => Q.q (i.inc r,z)) y
        (tauK C Y (reducedF AK r b c) y) := by
  rw [verticalQuotient_eq Q A AK hA, horizontalBracket AK r hv hw, map_neg]
  rfl

def quotientBracket (Q : AssociatedQuotient π Y.model X.model Y.carrier X.carrier)
    (A : PrincipalConnection π) (AK : PrincipalConnection i.bundle)
    (r : R) (y : Y.carrier) (b c : S.model) : X.model :=
  verticalQuotient Q i A r y
    (VectorField.lieBracket ℝ (liftedGerm AK r b) (liftedGerm AK r c) ((chartAt D r) r))

theorem quotientCurvature20
    (Q : AssociatedQuotient π Y.model X.model Y.carrier X.carrier)
    (A : PrincipalConnection π) (AK : PrincipalConnection i.bundle) (hA : IsUnitary i A AK)
    (r : R) (b c : S.model) (y : Y.carrier) :
    component20 (S := S) (Y := X) (quotientBracket Q A AK r y) b c = 0 := by
  let t := tangentD ℂ Y.model X.model (fun z => Q.q (i.inc r,z)) y
  have he (u v : S.model) : quotientBracket Q A AK r y u v =
      t (tauK C Y (reducedF AK r u v) y) :=
    verticalBracket_eq Q A AK hA r y
      (Classical.choose_spec (exists_horizontalGerm AK r u))
      (Classical.choose_spec (exists_horizontalGerm AK r v))
  have h := congrArg t (pushedCurvature20 A AK hA r b c y)
  simpa only [component20, he, map_smul, map_add, map_sub, map_zero] using h

end ComplexFiberBundle.Geometry.ChernConnections.Assoc423
end
