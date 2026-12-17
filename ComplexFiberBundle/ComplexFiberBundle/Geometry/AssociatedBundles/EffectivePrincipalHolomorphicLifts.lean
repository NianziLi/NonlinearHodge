import ComplexFiberBundle.Geometry.AssociatedBundles.OrbitBundleTangents
import ComplexFiberBundle.Geometry.AssociatedBundles.VerticalFieldRetraction
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

noncomputable section
open Filter Set
open scoped Manifold ContDiff Topology Classical BigOperators
open NonlinearHodge NonlinearHodge.PaperGeometry
open NzLean.Arithmetic.AssociatedTau
open NzLean.ComplexGeometry.HolomorphicTau
open NzLean.HolomorphicConnections.RetractEffectiveDolbeaultPrimitives
  (EffectivePresentation lieCoordinates signedAction signedAction_apply adChange adChange_coordinates)

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

namespace ComplexFiberBundle.Geometry.AssociatedBundles.EffectiveLifts

universe u

/- Li–Sheng, arXiv:2602.13838v3, §3, Corollary 3.8, source line 1246.
   We use Čech representatives of the extension classes. A holomorphic
   horizontal lift supplies the associated primitive. The equivariant
   retraction of Lemma 2.35 sends it to a principal Atiyah primitive.
   The resulting gauge identity glues the principal horizontal lift.

   The reductivity convention at source line 1052 is the one in
   FiniteSplittingOfReductiveAction. Reductive specifies the identity
   component, finitely many coset representatives and a compact real
   Lie group whose complexification is that component. IsComplexification
   requires restriction along the compact-form homomorphism to biject
   holomorphic homomorphisms with continuous ones for every complex Lie
   target. HolomorphicHom tests the coordinate maps on the component.
   The imported invariantRetract uses compact averaging, extension of
   intertwining and finite-component averaging. Its consequences
   tauComplement and productSplitting are used below.

   This supplies the lifting implication used in Corollary 3.24.
   General Serre separation, Hodge bounds and the cover and group
   geometry for that parent are separate mathematical inputs. -/

section Translation

variable {E Z : ComplexManifold.{u}} [Group E.carrier]

def rightD (E : ComplexManifold.{u}) [Group E.carrier] (p : E.carrier) :
    E.model →L[ℂ] E.model := jac E E 1 p (fun x => x*p)

def logR (E : ComplexManifold.{u}) [Group E.carrier] (p : E.carrier) :
    E.model →L[ℂ] E.model := jac E E p 1 (fun x => x*p⁻¹)

private theorem regR (hm : HolTwo E E E (fun g k => g*k))
    (x p b : E.carrier) (h : x*p = b) :
    Regular E E x b (fun t => t*p) :=
  (restrictions hm x p b (by rw [h]; exact here E b)).1

private theorem regL (hm : HolTwo E E E (fun g k => g*k))
    (g x b : E.carrier) (h : g*x = b) :
    Regular E E x b (fun t => g*t) :=
  (restrictions hm g x b (by rw [h]; exact here E b)).2

private theorem rightGraphHol {M : ComplexManifold.{u}}
    (hm : HolTwo E E E (fun g k => g*k))
    (s : M.carrier) (c : E.carrier) (F : M.model → E.model)
    (hF : ContDiffAt ℂ ∞ F (center M s)) :
    ContDiffAt ℂ ∞ (fun z : M.model × E.model =>
      jac E E (back E c z.2) c id (rightD E (back E c z.2) (F z.1)))
      (center M s,center E c) := by
  let L := jointCoord E E E (fun g k => g*k) 1 c c
  let p := (center M s,center E c)
  let P : M.model × E.model → E.model × E.model := fun z => (center E 1,z.2)
  have hc : (1 : E.carrier)*c ∈ (frame E c).source := by
    rw [one_mul]
    exact here E c
  have h : ContDiffAt ℂ ∞ L (center E 1,center E c) := (hm 1 c c hc).2
  have hd : ContDiffAt ℂ ∞ (fderiv ℂ L) (P p) := h.fderiv_right (by simp)
  have hP : ContDiffAt ℂ ∞ P p := by
    unfold P
    fun_prop
  have h₁ : ContDiffAt ℂ ∞ (fun z : M.model × E.model => z.1) p := by fun_prop
  have h₂ : ContDiffAt ℂ ∞ (fun z : M.model × E.model => z.2) p := by fun_prop
  have hf : ContDiffAt ℂ ∞ F ((fun z : M.model × E.model => z.1) p) := hF
  have hV : ContDiffAt ℂ ∞ (fun z : M.model × E.model => (F z.1,(0 : E.model))) p :=
    (hf.comp p h₁).prodMk contDiffAt_const
  have hL : ContDiffAt ℂ ∞ (fun z : M.model × E.model =>
      fderiv ℂ L (P z) (F z.1,0)) p := (hd.comp p hP).clm_apply hV
  have h₀ : ContDiffAt ℂ 1 L (center E 1,center E c) := h.of_le (by simp)
  have dn : ∀ᶠ q in 𝓝 (center E 1,center E c), DifferentiableAt ℂ L q := by
    have de : ∀ᶠ q in 𝓝 (center E 1,center E c), ContDiffAt ℂ 1 L q :=
      h₀.eventually (by simp)
    exact de.mono fun _ hq => hq.differentiableAt (by simp)
  have tgt : ∀ᶠ z in 𝓝 (center E c), z ∈ (frame E c).target :=
    (frame E c).open_target.mem_nhds ((frame E c).map_source (here E c))
  apply hL.congr_of_eventuallyEq
  filter_upwards [h₂.continuousAt.eventually tgt,hP.continuousAt.eventually dn]
    with z hz hdz
  let g := back E c z.2
  have hg : (1 : E.carrier)*g ∈ (frame E c).source := by
    rw [one_mul]
    exact (frame E c).map_target hz
  have hreg : Regular E E g c (fun x => x) := by
    simpa only [one_mul] using (restrictions hm 1 g c hg).2
  have eq := jacChain (regR hm 1 g g (one_mul g)) (one_mul g) hreg
  have d : DifferentiableAt ℂ L (center E 1,z.2) := hdz
  change jac E E g c (fun x => x) (rightD E g (F z.1)) =
    fderiv ℂ L (center E 1,z.2) (F z.1,0)
  rw [firstPartial d (F z.1)]
  exact (DFunLike.congr_fun eq (F z.1)).symm

private theorem firstAction (hm : HolTwo E E E (fun g k => g*k))
    {A : E.carrier → Z.carrier → Z.carrier} (ha : HolTwo E Z Z A)
    (unit : ∀ z, A 1 z = z) (mult : ∀ g k z, A (g*k) z = A g (A k z))
    (g : E.carrier) (z : Z.carrier) (u : E.model) :
    jac E Z g (A g z) (fun k => A k z) u =
      jac E Z 1 (A g z) (fun k => A k (A g z)) (logR E g u) := by
  have hh := (restrictions ha 1 (A g z) (A g z)
    (by rw [unit]; exact here Z _)).1
  have h := jacChain (regR hm g g⁻¹ 1 (mul_inv_cancel g)) (mul_inv_cancel g) hh
  have he : (fun k => A k (A g z)) ∘ (fun k : E.carrier => k*g⁻¹) =
      (fun k => A k z) := by
    funext k
    change A (k*g⁻¹) (A g z) = A k z
    rw [← mult,mul_assoc,inv_mul_cancel,mul_one]
  rw [he] at h
  exact DFunLike.congr_fun h u

private theorem rightChain (hm : HolTwo E E E (fun g k => g*k))
    (p k : E.carrier) (u : E.model) :
    jac E E p (p*k) (fun x => x*k) (rightD E p u) = rightD E (p*k) u := by
  have h := jacChain (regR hm 1 p p (one_mul p)) (one_mul p)
    (regR hm p k (p*k) rfl)
  have he : (fun x : E.carrier => x*k) ∘ (fun x : E.carrier => x*p) =
      (fun x => x*(p*k)) := funext fun x => mul_assoc x p k
  rw [he] at h
  exact (DFunLike.congr_fun h u).symm

private theorem leftAd (hm : HolTwo E E E (fun g k => g*k))
    (g p : E.carrier) (u : E.model) :
    jac E E p (g*p) (fun x => g*x) (rightD E p u) =
      rightD E (g*p) (jac E E 1 1 (fun x => g*x*g⁻¹) u) := by
  have h₁ := jacChain (regR hm 1 p p (one_mul p)) (one_mul p)
    (regL hm g p (g*p) rfl)
  have h₂ := jacChain (regL hm g 1 g (mul_one g)) (mul_one g)
    (regR hm g p (g*p) rfl)
  have commute : (fun x : E.carrier => g*x) ∘ (fun x : E.carrier => x*p) =
      (fun x : E.carrier => x*p) ∘ (fun x : E.carrier => g*x) :=
    funext fun x => (mul_assoc g x p).symm
  rw [commute,h₂] at h₁
  have h₃ := jacChain (regR hm g g⁻¹ 1 (mul_inv_cancel g)) (mul_inv_cancel g)
    (regR hm 1 (g*p) (g*p) (one_mul _))
  have cancel : (fun x : E.carrier => x*(g*p)) ∘ (fun x : E.carrier => x*g⁻¹) =
      (fun x => x*p) := by
    funext x
    change (x*g⁻¹)*(g*p) = x*p
    rw [mul_assoc,← mul_assoc g⁻¹ g p,inv_mul_cancel,one_mul]
  rw [cancel] at h₃
  rw [h₃] at h₁
  have h₄ : jac E E 1 1 (fun x => g*x*g⁻¹) =
      (jac E E g 1 (fun x => x*g⁻¹)).comp (jac E E 1 g (fun x => g*x)) :=
    jacChain (regL hm g 1 g (mul_one g)) (mul_one g)
      (regR hm g g⁻¹ 1 (mul_inv_cancel g))
  rw [h₄]
  exact DFunLike.congr_fun h₁.symm u

end Translation

/-- Transport a fixed vector in the chart at s to the chart at t. -/
def chartVector (M : ComplexManifold.{u}) (s t : M.carrier) (v : M.model) : M.model :=
  fderiv ℂ (fun z : M.model => frame M t ((frame M s).symm z)) (frame M s t) v

private theorem chartVector_self (M : ComplexManifold.{u}) (s : M.carrier) (v : M.model) :
    chartVector M s s v = v := by
  have h : (fun z : M.model => frame M s ((frame M s).symm z)) =ᶠ[𝓝 (frame M s s)]
      (id : M.model → M.model) := by
    filter_upwards [(frame M s).open_target.mem_nhds
      ((frame M s).map_source (here M s))] with z hz
    exact (frame M s).right_inv hz
  unfold chartVector
  rw [h.fderiv_eq,fderiv_id]
  rfl

section Retraction

private theorem holomorphicFromScalars {M : ComplexManifold.{u}} {V : Type u}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    (s : M.carrier) (F : M.carrier → V)
    (h : ∀ l : V →ₗ[ℂ] ℂ, ScalarAt M s (fun t => l (F t))) :
    ContDiffAt ℂ ∞ (fun z => F (back M s z)) (center M s) := by
  let b := Module.finBasis ℂ V
  have sums (I : Finset (Fin (Module.finrank ℂ V))) :
      ContDiffAt ℂ ∞
        (fun z => ∑ i ∈ I, b.repr (F (back M s z)) i • b i) (center M s) := by
    induction I using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact contDiffAt_const
    | @insert i I hi ih =>
      have hl := h (b.coord i)
      change ContDiffAt ℂ ∞ (fun z => b.repr (F (back M s z)) i) (center M s) at hl
      have hc : ContDiffAt ℂ ∞ (fun _ : M.model => b i) (center M s) := contDiffAt_const
      simp only [Finset.sum_insert hi]
      exact (hl.smul hc).add ih
  apply (sums Finset.univ).congr_of_eventuallyEq
  exact Eventually.of_forall fun z => (b.sum_repr (F (back M s z))).symm

variable {E Y : ComplexManifold.{u}} [Group E.carrier] [MulAction E.carrier Y.carrier]
  [FiniteDimensional ℂ (H0 Y)]

private theorem push_eval (e : ComplexGroup E) (a : HolAction E Y)
    (g : E.carrier) (F : H0 Y) (y : Y.carrier) :
    ((fieldRep e a).act g F).val (g • y) =
      jac Y Y y (g • y) (fun z => g • z) (F.val y) := by
  change leftDerivative E Y g (g⁻¹ • (g • y)) (F.val (g⁻¹ • (g • y))) = _
  rw [inv_smul_smul]
  rfl

variable {G : ComplexManifold.{u}} [Group G.carrier] [MulAction G.carrier Y.carrier]

/-- The splitting in product charts from Lemma 2.35, transported
    through the proved identification of the effective Lie algebra.
    The final clause applies to jointly holomorphic families of fields. -/
private theorem fieldRetraction (S : ComplexManifold.{u})
    (D : EffectivePresentation G E Y)
    (red : NzLean.ComplexGeometry.HolomorphicTau.Reductive E) :
    ∃ R : H0 Y →ₗ[ℂ] E.model,
      (∀ u : E.model, R (signedAction D u) = u) ∧
      (∀ (g : G.carrier) (F : H0 Y),
        R ((fieldRep D.groupHol D.actionHol).act (D.q g) F) = adChange D g (R F)) ∧
      ∀ (s : S.carrier) (F : S.carrier → H0 Y), ProductFieldAt S Y s F →
        ContDiffAt ℂ ∞ (fun z => R (F (back S s z))) (center S s) := by
  obtain ⟨r,hr,hrG,_,hrHol⟩ := productSplitting S D.groupHol D.actionHol red
  let I := lieCoordinates D
  let R : H0 Y →ₗ[ℂ] E.model := I.symm.toLinearMap.comp r
  have rep (F : H0 Y) : I (R F) = r F := I.apply_symm_apply _
  refine ⟨R,?_,?_,?_⟩
  · intro u
    apply I.injective
    rw [rep]
    exact hr (I u)
  · intro g F
    apply I.injective
    rw [rep,hrG (D.q g) F,← rep F]
    exact adChange_coordinates D g (R F)
  · intro s F hF
    apply holomorphicFromScalars (M := S) s (fun t => R (F t))
    intro l
    exact hrHol s F hF (l.comp I.symm.toLinearMap)

end Retraction

variable {S G P : ComplexManifold.{u}} [Group G.carrier]
variable (B : NzLean.ComplexGeometry.HolomorphicTau.Principal S G P)

section Associated

variable (Y : ComplexManifold.{u}) [MulAction G.carrier Y.carrier]

abbrev AssociatedLift := ∀ (s : S.carrier) (x : Quotient (pairOrbit B Y s)),
  S.model →ₗ[ℂ] ↥(associatedTangent B Y s x)

def verticalField (L : AssociatedLift B Y) (i s : S.carrier) :
    S.model →ₗ[ℂ] (Y.carrier → Y.model) :=
  if hi : s ∈ B.domain i then
    LinearMap.pi (fun y : Y.carrier => ({
      toFun := fun v => (L s ((associatedChart B Y i s hi).symm y) v).val.2 ⟨i,hi⟩
      map_add' := by
        intro v w
        rw [map_add]
        rfl
      map_smul' := by
        intro c v
        rw [map_smul]
        rfl
    } : S.model →ₗ[ℂ] Y.model))
  else 0

/-- A holomorphic splitting of TX → f*TS on the diagonal quotient.
    All its charts and their derivatives use the original G-action.
    The holomorphy test is joint in base and fiber coordinates. -/
structure AssociatedConnection where
  lift : AssociatedLift B Y
  projects : ∀ s x v, (lift s x v).val.1 = v
  hol : ∀ i s : S.carrier, s ∈ B.domain i → ∀ (v : S.model) (c : Y.carrier),
    ContDiffAt ℂ ∞ (fun z : S.model × Y.model =>
      jac Y Y (back Y c z.2) c id
        (verticalField B Y lift i (back S s z.1)
          (chartVector S s (back S s z.1) v) (back Y c z.2)))
      (center S s,center Y c)

private theorem verticalHol (L : AssociatedConnection B Y) (i s : S.carrier) (v : S.model) :
    verticalField B Y L.lift i s v ∈ H0 Y := by
  by_cases hi : s ∈ B.domain i
  · intro c
    have inc : ContDiffAt ℂ ∞ (fun z : Y.model => (center S s,z)) (center Y c) := by
      fun_prop
    have h := (L.hol i s hi v c).comp (center Y c) inc
    simp only [Function.comp_def,back_center,chartVector_self] at h
    exact h
  · unfold verticalField
    rw [dite_eq_right hi]
    exact (H0 Y).zero_mem

def coefficient (L : AssociatedConnection B Y) (i s : S.carrier) : S.model →ₗ[ℂ] H0 Y :=
  (verticalField B Y L.lift i s).codRestrict (H0 Y) (verticalHol B Y L i s)

private theorem coefficient_joint (L : AssociatedConnection B Y) (i s : S.carrier)
    (hi : s ∈ B.domain i) (v : S.model) :
    ProductFieldAt S Y s (fun t => coefficient B Y L i t (chartVector S s t v)) := by
  intro c
  exact L.hol i s hi v c

private theorem coefficient_eval (L : AssociatedConnection B Y)
    (i s : S.carrier) (hi : s ∈ B.domain i)
    (x : Quotient (pairOrbit B Y s)) (v : S.model) :
    (L.lift s x v).val.2 ⟨i,hi⟩ =
      (coefficient B Y L i s v).val (associatedChart B Y i s hi x) := by
  change (L.lift s x v).val.2 ⟨i,hi⟩ =
    verticalField B Y L.lift i s v (associatedChart B Y i s hi x)
  unfold verticalField
  rw [dite_eq_left hi]
  change (L.lift s x v).val.2 ⟨i,hi⟩ =
    (L.lift s ((associatedChart B Y i s hi).symm
      (associatedChart B Y i s hi x)) v).val.2 ⟨i,hi⟩
  rw [Equiv.symm_apply_apply]

end Associated

variable {E Y : ComplexManifold.{u}} [Group E.carrier] [MulAction G.carrier Y.carrier]
variable (q : EffectiveQuotient G E Y)

/-- A holomorphic principal connection on the kernel quotient.
    The horizontal splitting is right-equivariant and has local
    holomorphic principal forms with jointly holomorphic graphs. -/
structure EffectiveConnection where
  lift : ∀ (s : S.carrier) (p : Quotient (kernelOrbit B Y s)),
    S.model →ₗ[ℂ] ↥(principalTangent B q s p)
  projects : ∀ s p v, (lift s p v).val.1 = v
  equivariant : ∀ (s : S.carrier) (p : Quotient (kernelOrbit B Y s))
    (k : E.carrier) (v : S.model) (i : FrameIndex B s),
    (lift s (rightAction B q s p k) v).val.2 i =
      jac E E (principalChart B q i.val s i.property p)
        (principalChart B q i.val s i.property (rightAction B q s p k))
        (fun z => z*k) ((lift s p v).val.2 i)
  form : S.carrier → S.carrier → S.model →ₗ[ℂ] E.model
  graph : ∀ (i s : S.carrier) (hi : s ∈ B.domain i)
    (p : Quotient (kernelOrbit B Y s)) (v : S.model),
    (lift s p v).val.2 ⟨i,hi⟩ = rightD E (principalChart B q i s hi p) (-(form i s v))
  formHol : ∀ i s : S.carrier, s ∈ B.domain i → ∀ v : S.model,
    ContDiffAt ℂ ∞ (fun z => form i (back S s z)
      (chartVector S s (back S s z) v)) (center S s)
  hol : ∀ i s : S.carrier, s ∈ B.domain i → ∀ (v : S.model) (c : E.carrier),
    ContDiffAt ℂ ∞ (fun z : S.model × E.model =>
      jac E E (back E c z.2) c id
        (rightD E (back E c z.2)
          (-(form i (back S s z.1) (chartVector S s (back S s z.1) v)))))
      (center S s,center E c)

/-- Čech comparison underlying Theorem 2.37. The two expressions
    for the associated overlap agree before differentiation. The
    signed infinitesimal action then gives the associated coboundary. -/
private theorem fieldDifference [MulAction E.carrier Y.carrier]
    [FiniteDimensional ℂ (H0 Y)] (D : EffectivePresentation G E Y)
    (hq : D.q = q.hom) (L : AssociatedConnection B Y) (i j s : S.carrier)
    (hi : s ∈ B.domain i) (hj : s ∈ B.domain j) (v : S.model) :
    coefficient B Y L i s v =
      (fieldRep D.groupHol D.actionHol).act (D.q (baseChange B i j s))
        (coefficient B Y L j s v) -
      signedAction D (logR E (projected B q i j s) (transitionD B q i j s v)) := by
  apply Subtype.ext
  funext y
  obtain ⟨x,hx⟩ := (associatedChart B Y i s hi).surjective y
  let k := projected B q i j s
  let z := associatedChart B Y j s hj x
  have acts (g : G.carrier) (w : Y.carrier) : q.hom g • w = g • w := by
    rw [← hq]
    exact D.acts g w
  have hz : associatedChart B Y i s hi x = k • z := by
    change associatedChart B Y i s hi x = q.hom (baseChange B i j s) • z
    rw [acts]
    exact associatedChange B Y i j s hi hj x
  have transport : verticalD S G Y (fun g w => g • w) (baseChange B i j) s z
        (associatedChart B Y i s hi x) =
      verticalD S E Y (fun g w => g • w) (projected B q i j) s z
        (associatedChart B Y i s hi x) := by
    have he : overlapMap S G Y (fun g w => g • w) (baseChange B i j) s z
          (associatedChart B Y i s hi x) =
        overlapMap S E Y (fun g w => g • w) (projected B q i j) s z
          (associatedChart B Y i s hi x) := by
      funext p
      exact congrArg (fun w : Y.carrier =>
        (p.1, frame Y (associatedChart B Y i s hi x) w))
        (acts (baseChange B i j (back S s p.1)) (back Y z p.2)).symm
    unfold verticalD
    rw [he]
  have ht := (L.lift s x v).property (⟨i,hi⟩ : FrameIndex B s) ⟨j,hj⟩
  change (L.lift s x v).val.2 ⟨i,hi⟩ =
    verticalD S G Y (fun g w => g • w) (baseChange B i j) s z
      (associatedChart B Y i s hi x)
      ((L.lift s x v).val.1,(L.lift s x v).val.2 ⟨j,hj⟩) at ht
  rw [transport,L.projects,coefficient_eval B Y L i s hi x v,
    coefficient_eval B Y L j s hj x v,hz] at ht
  have hd : verticalD S E Y (fun g w => g • w) (projected B q i j) s z (k • z)
      (v,(coefficient B Y L j s v).val z) =
      jac E Y k (k • z) (fun g => g • z) (transitionD B q i j s v) +
      jac Y Y z (k • z) (fun w => k • w) ((coefficient B Y L j s v).val z) :=
    verticalD_apply (S := S) (E := E) (Z := Y) (A := fun g w => g • w)
      (g := projected B q i j) (s := s) (z := z) (w := k • z)
      D.actionHol (projectedHol B q i j s hi hj) (here Y (k • z)) v
      ((coefficient B Y L j s v).val z)
  have hb := firstAction D.groupHol.1 D.actionHol (one_smul E.carrier)
    (fun g l w => mul_smul g l w) k z (transitionD B q i j s v)
  rw [hd,hb] at ht
  have sign (u : E.model) (w : Y.carrier) :
      (signedAction D u).val w = -(jac E Y 1 w (fun g => g • w) u) :=
    signedAction_apply D u w
  rw [hq]
  change (coefficient B Y L i s v).val y =
    ((fieldRep D.groupHol D.actionHol).act k (coefficient B Y L j s v)).val y -
      (signedAction D (logR E k (transitionD B q i j s v))).val y
  rw [← hx,hz,push_eval,sign,sub_neg_eq_add,add_comm]
  exact ht

private def horizontalGraph
    (A : S.carrier → S.carrier → S.model →ₗ[ℂ] E.model)
    (s : S.carrier) (p : Quotient (kernelOrbit B Y s)) :
    S.model →ₗ[ℂ] (S.model × (FrameIndex B s → E.model)) :=
  (LinearMap.id : S.model →ₗ[ℂ] S.model).prod
    (LinearMap.pi (fun i : FrameIndex B s =>
      (rightD E (principalChart B q i.val s i.property p)).toLinearMap.comp
        (-(A i.val s))))

/-- A principal Atiyah primitive gives a compatible horizontal graph.
    Right translation proves equivariance. Differentiating multiplication
    proves joint holomorphy of the resulting splitting. -/
private theorem descend (hm : HolTwo E E E (fun g k => g*k))
    (A : S.carrier → S.carrier → S.model →ₗ[ℂ] E.model)
    (gauge : ∀ (i j s : S.carrier), s ∈ B.domain i → s ∈ B.domain j →
      ∀ v : S.model, -(A i s v) =
        logR E (projected B q i j s) (transitionD B q i j s v) +
        jac E E 1 1 (fun t => projected B q i j s * t * (projected B q i j s)⁻¹)
          (-(A j s v)))
    (hol : ∀ i s : S.carrier, s ∈ B.domain i → ∀ v : S.model,
      ContDiffAt ℂ ∞ (fun z => A i (back S s z)
        (chartVector S s (back S s z) v)) (center S s)) :
    Nonempty (EffectiveConnection B q) := by
  have tangent (s : S.carrier) (p : Quotient (kernelOrbit B Y s)) (v : S.model) :
      horizontalGraph B q A s p v ∈ principalTangent B q s p := by
    intro i j
    let g := projected B q i.val j.val s
    let pi := principalChart B q i.val s i.property p
    let pj := principalChart B q j.val s j.property p
    have hp : pi = g*pj := principalChange B q i.val j.val s i.property j.property p
    change rightD E pi (-(A i.val s v)) =
      verticalD S E E (fun k z => k*z) (projected B q i.val j.val) s pj pi
        (v,rightD E pj (-(A j.val s v)))
    have hd : verticalD S E E (fun k z => k*z) (projected B q i.val j.val) s pj (g*pj)
        (v,rightD E pj (-(A j.val s v))) =
        jac E E g (g*pj) (fun k => k*pj) (transitionD B q i.val j.val s v) +
        jac E E pj (g*pj) (fun k => g*k) (rightD E pj (-(A j.val s v))) :=
      verticalD_apply (S := S) (E := E) (Z := E) (A := fun a b => a*b)
        (g := projected B q i.val j.val) (s := s) (z := pj) (w := g*pj)
        hm (projectedHol B q i.val j.val s i.property j.property)
        (here E (g*pj)) v (rightD E pj (-(A j.val s v)))
    have hb : jac E E g (g*pj) (fun k => k*pj) (transitionD B q i.val j.val s v) =
        rightD E (g*pj) (logR E g (transitionD B q i.val j.val s v)) :=
      firstAction hm hm (fun z => one_mul z) (fun k l z => mul_assoc k l z)
        g pj (transitionD B q i.val j.val s v)
    rw [hp,hd,hb,leftAd hm g pj,gauge i.val j.val s i.property j.property v,map_add]
  let L (s : S.carrier) (p : Quotient (kernelOrbit B Y s)) :
      S.model →ₗ[ℂ] ↥(principalTangent B q s p) :=
    (horizontalGraph B q A s p).codRestrict (principalTangent B q s p) (tangent s p)
  refine ⟨{
    lift := L
    projects := fun _ _ _ => rfl
    equivariant := ?_
    form := A
    graph := fun _ _ _ _ _ => rfl
    formHol := hol
    hol := fun i s hs v c => rightGraphHol (M := S) hm s c
      (fun z => -(A i (back S s z) (chartVector S s (back S s z) v))) (hol i s hs v).neg
  }⟩
  intro s p k v i
  change rightD E (principalChart B q i.val s i.property (rightAction B q s p k))
      (-(A i.val s v)) =
    jac E E (principalChart B q i.val s i.property p)
      (principalChart B q i.val s i.property (rightAction B q s p k))
      (fun z => z*k)
      (rightD E (principalChart B q i.val s i.property p) (-(A i.val s v)))
  rw [rightAction_inChart]
  exact (rightChain hm _ _ _).symm

/-- Corollary 3.8. For a holomorphic principal G-bundle B and a
    holomorphic G-action on Y, reductivity of the effective quotient
    and finite dimensionality of H⁰(Y,TY) allow every holomorphic
    connection on P ×_G Y to yield a holomorphic principal connection
    on P modulo the action kernel. The quotient action is constructed
    from the original action in the proof. -/
theorem associatedImpliesEffective
    (hg : ComplexGroup G) (ha : HolAction G Y)
    (red : NzLean.ComplexGeometry.HolomorphicTau.Reductive E)
    [FiniteDimensional ℂ (H0 Y)]
    (hf : Nonempty (AssociatedConnection B Y)) :
    Nonempty (EffectiveConnection B q) := by
  obtain ⟨L⟩ := hf
  letI : MulAction E.carrier Y.carrier := q.action
  have acts : ∀ (g : G.carrier) (y : Y.carrier), q.hom g • y = g • y :=
    fun g y => q.agrees g y
  let D : EffectivePresentation G E Y := {
    q := q.hom
    onto := q.onto
    kernel := q.kernel
    acts := acts
    groupHol := q.groupHol hg
    actionHol := q.actionHol ha acts
    quotientHol := fun g => q.hol g (q.hom g) (here E _)
  }
  obtain ⟨R,hLeft,hEquiv,hHol⟩ := fieldRetraction S D red
  let A (i s : S.carrier) : S.model →ₗ[ℂ] E.model :=
    R.comp (coefficient B Y L i s)
  refine descend B q D.groupHol.1 A ?_ ?_
  · intro i j s hi hj v
    have gauge : A i s v =
        jac E E 1 1 (fun t => projected B q i j s * t * (projected B q i j s)⁻¹)
          (A j s v) - logR E (projected B q i j s) (transitionD B q i j s v) := by
      have h := congrArg R (fieldDifference B q D rfl L i j s hi hj v)
      rw [map_sub,hEquiv,hLeft] at h
      exact h
    rw [gauge,neg_sub,map_neg,sub_eq_add_neg]
  · intro i s hs v
    exact hHol s (fun t => coefficient B Y L i t (chartVector S s t v))
      (coefficient_joint B Y L i s hs v)

end ComplexFiberBundle.Geometry.AssociatedBundles.EffectiveLifts
end