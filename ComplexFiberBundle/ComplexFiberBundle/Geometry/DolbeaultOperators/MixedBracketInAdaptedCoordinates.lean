import ComplexFiberBundle.Geometry.DolbeaultOperators.DolbeaultOperator
import ComplexFiberBundle.Geometry.DolbeaultOperators.MixedBracketTensor

noncomputable section

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2700000

open Filter Topology
open scoped Manifold ContDiff BigOperators
open Complex (I)
open NonlinearHodge NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.ComplexConnections
open NzLean.ComplexGeometry.AdaptedLifts
open NzLean.ComplexGeometry.MixedBracketTensor

namespace NzLean.ComplexGeometry.MixedBracketInAdaptedCoordinates

/- Li–Sheng, arXiv:2602.13838v3, §2, Connections, proof of Lemma 2.9,
line 535. We compute the normal mixed bracket in an adapted frame.
The split complexification, operator plane, quotient and coordinate Lie
bracket are those of MixedBracketTensor. All smoothness conditions are
conditions on germs in the chosen chart. -/

universe u v

variable {n m : ℕ}

/- QOp is the subtype of complex-linear splittings into the actual
quotient by Vbar, as defined in QuotientDolbeaultCorrespondence and
specialized in SmoothGluingOfInducingLifts. The following calculations
check which components survive this quotient. -/

lemma sameVbarClass (z w : Tang n m) :
    (Vbar n m).mkQ z = (Vbar n m).mkQ w ↔
      z.1 = w.1 ∧ barProj z = barProj w := by
  rw [← sub_eq_zero, ← map_sub]
  change (z - w ∈ LinearMap.ker (Vbar n m).mkQ) ↔ _
  rw [Submodule.ker_mkQ]
  change (z - w ∈ vertical n m) ↔ _
  rw [mem_vertical, map_sub]
  change z.1 - w.1 = 0 ∧ barProj z - barProj w = 0 ↔ _
  rw [sub_eq_zero, sub_eq_zero]

/-- The plane used by qD is the inverse image of the operator graph.
This is the description of Ebar in inverseImage_quotientOperator. -/
lemma planeAsGraph (d : QOp n m) :
    plane d = (LinearMap.range d.val).comap (Vbar n m).mkQ := by
  apply Submodule.ext
  intro z
  change z ∈ plane d ↔ ∃ b, d.val b = (Vbar n m).mkQ z
  constructor
  · intro hz
    refine ⟨barProj z, ?_⟩
    exact (standard_represents d (barProj z)).symm.trans
      ((sameVbarClass (standardLift d (barProj z)) z).mpr
        ⟨((mem_plane d z).mp hz).symm, standard_base d (barProj z)⟩)
  · rintro ⟨b, hb⟩
    have h := (sameVbarClass z (standardLift d b)).mp
      (hb.symm.trans (standard_represents d b).symm)
    have e : barProj z = b := h.2.trans (standard_base d b)
    rw [mem_plane, e]
    exact h.1

/-- The two unrestricted vertical blocks of a coordinate lift.
Base01 m here denotes the conjugate of the m-dimensional fiber model.
G is the holomorphic vertical block and K the conjugate vertical block. -/
def blockLift (G : Base01 n →ₗ[ℂ] BVec m)
    (K : Base01 n →ₗ[ℂ] Base01 m) : Lift n m where
  toFun b := (((0 : BVec n), G b), toConj (ofConj b, ofConj (K b)))
  map_add' b c := by
    apply Prod.ext
    · apply Prod.ext
      · exact (zero_add (0 : BVec n)).symm
      · exact map_add G b c
    · change toConj (ofConj (b + c), ofConj (K (b + c))) =
        toConj (ofConj b, ofConj (K b)) + toConj (ofConj c, ofConj (K c))
      rw [map_add K] <;> rfl
  map_smul' a b := by
    apply Prod.ext
    · apply Prod.ext
      · change (0 : BVec n) = a • (0 : BVec n)
        rw [smul_zero]
      · exact map_smul G a b
    · have hs : (ofConj (a • b), ofConj (K (a • b))) =
          ofConj (a • toConj (ofConj b, ofConj (K b))) := by
        simp only [map_smul, ofConj_smul] <;> rfl
      exact congrArg (fun z : TVec n m => toConj z) hs

/-- Every projecting lift descends to a splitting of the quotient.
The projection identity reduces to quotientToBase_mk. -/
def operatorOfLift (k : Lift n m) (hk : Projects k) : QOp n m :=
  ⟨(Vbar n m).mkQ.comp k, fun b => hk b⟩

lemma operatorOfLift_represents (k : Lift n m) (hk : Projects k) :
    Represents (operatorOfLift k hk) k := fun _ => rfl

/-- The operator associated to the holomorphic vertical block G. -/
def blockOperator (G : Base01 n →ₗ[ℂ] BVec m) : QOp n m :=
  operatorOfLift (blockLift G 0) (fun _ => rfl)

/-- For every pair of complex-linear blocks the induced operator exists,
is unique and depends only on G. This applies pointwise to arbitrary
smooth families of the two blocks. -/
lemma blocksRepresent (G : Base01 n →ₗ[ℂ] BVec m)
    (K : Base01 n →ₗ[ℂ] Base01 m) (d : QOp n m) :
    Represents d (blockLift G K) ↔ d = blockOperator G := by
  have hr : Represents (blockOperator G) (blockLift G K) := by
    intro b
    exact (sameVbarClass (blockLift G K b) (blockLift G 0 b)).mpr ⟨rfl, rfl⟩
  constructor
  · intro h
    apply Subtype.ext
    apply LinearMap.ext
    intro b
    exact (h b).symm.trans (hr b)
  · intro e
    rw [e]
    exact hr

/-- The atlas condition FiberLinear concerns only the restriction of
an adapted real Jacobian to vertical vectors. In particular its block
from base directions to fiber directions can be arbitrary real-linear,
allowing dependence of fiber coordinates on conjugate base coordinates. -/
lemma fiberLinearOfVerticalBlock (J : TVec n m →L[ℝ] TVec n m)
    (L : BVec m →ₗ[ℂ] BVec m)
    (h : ∀ w : BVec m, J ((0 : BVec n), w) = ((0 : BVec n), L w)) :
    FiberLinear J := by
  have hi (w : BVec m) :
      I • ((0 : BVec n), w) = ((0 : BVec n), I • w) := by
    apply Prod.ext
    · change I • (0 : BVec n) = 0
      rw [smul_zero]
    · rfl
  rintro ⟨s, w⟩ hs
  change s = 0 at hs
  subst s
  constructor
  · rw [h] <;> rfl
  · rw [hi, h, h, map_smul L, hi]

/-- The conjugate vertical coordinate vector associated to w. -/
def antiAxis (w : BVec m) : vertical n m :=
  ⟨((0 : TVec n m), toConj ((0 : BVec n), w)),
    (mem_vertical _).mpr ⟨rfl, rfl⟩⟩

/-- Read the underlying vector of the conjugate vertical component. -/
def fiberRead : vertical n m →+ BVec m where
  toFun a := (ofConj a.1.2).2
  map_zero' := rfl
  map_add' := by
    intro a b
    rfl

lemma fiberRead_injective :
    Function.Injective (fiberRead (n := n) (m := m)) := by
  intro a b h
  have ha := (mem_vertical a.1).mp a.2
  have hb := (mem_vertical b.1).mp b.2
  apply Subtype.ext
  refine Prod.ext (ha.1.trans hb.1.symm) ?_
  have hf : (ofConj a.1.2).1 = (ofConj b.1.2).1 :=
    congrArg (fun z : Base01 n => ofConj z) (ha.2.trans hb.2.symm)
  have he : ofConj a.1.2 = ofConj b.1.2 := Prod.ext hf h
  exact congrArg (fun z : TVec n m => toConj z) he

lemma fiberRead_smul (c : ℂ) (a : vertical n m) :
    fiberRead (c • a) = starRingEnd ℂ c • fiberRead a := by
  change (ofConj (c • a.1.2)).2 = _
  rw [ofConj_smul] <;> rfl

/-- The coefficients a^{bar β} in the conjugate frame. -/
def antiCoord (W : Module.Basis (Fin m) ℂ (BVec m))
    (a : vertical n m) (β : Fin m) : ℂ :=
  starRingEnd ℂ (W.coord β (fiberRead a))

lemma expandAnti (W : Module.Basis (Fin m) ℂ (BVec m))
    (a : vertical n m) :
    (∑ β, antiCoord W a β • antiAxis (n := n) (W β)) = a := by
  have hc (z : ℂ) : starRingEnd ℂ (starRingEnd ℂ z) = z := star_star z
  apply fiberRead_injective
  simp only [map_sum, fiberRead_smul, antiCoord, hc]
  exact W.sum_repr (fiberRead a)

/-- The scalar Wirtinger derivative in the conjugate vertical direction.
For antiAxis w the real and imaginary directions are respectively
(0,w)/2 and i(0,w)/2, by realC_formula and imagC_formula. -/
def barPartial (w : BVec m) (g : TVec n m → ℂ) (p : TVec n m) : ℂ :=
  fderiv ℝ g p (realC (antiAxis (n := n) w).1) +
    I • fderiv ℝ g p (imagC (antiAxis (n := n) w).1)

/-- A holomorphic vertical vector in the operator plane must vanish.
Consequently its coordinate vectors remain independent in the quotient. -/
lemma independentClasses (d : QOp n m)
    (W : Module.Basis (Fin m) ℂ (BVec m)) :
    LinearIndependent ℂ (fun γ : Fin m =>
      qD d (frontIn ((0 : BVec n), W γ))) := by
  let L : BVec m →ₗ[ℂ] NormalFiber d :=
    (qD d).comp (frontIn.comp (LinearMap.inr ℂ (BVec n) (BVec m)))
  have hker (a : BVec m) (h : L a = 0) : a = 0 := by
    have hk : frontIn ((0 : BVec n), a) ∈ LinearMap.ker (plane d).mkQ := h
    rw [Submodule.ker_mkQ] at hk
    have he := (mem_plane d _).mp hk
    have hb : barProj (frontIn ((0 : BVec n), a)) = 0 := rfl
    rw [hb, map_zero] at he
    exact congrArg Prod.snd he
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  refine (Fintype.linearIndependent_iff.mp W.linearIndependent) c ?_
  apply hker
  simp only [map_sum, map_smul]
  exact hc

lemma baseReal (r : ℝ) (b : BVec n) :
    toConj (r • b) = (r : ℂ) • toConj b := by
  have h : ofConj ((r : ℂ) • toConj b) = r • b := by
    rw [ofConj_smul, show starRingEnd ℂ (r : ℂ) = (r : ℂ) by simp] <;>
      exact (RCLike.real_smul_eq_coe_smul (K := ℂ) r b).symm
  exact congrArg (fun z : BVec n => toConj z) h.symm

/-- Both blocks of a lift are real-linear on the underlying base space. -/
def liftFirst (k : Lift n m) : BVec n →L[ℝ] TVec n m :=
  LinearMap.toContinuousLinearMap
    ({ toFun := fun b => (k (toConj b)).1
       map_add' := by
         intro b c
         change (k (toConj b + toConj c)).1 =
           (k (toConj b)).1 + (k (toConj c)).1
         rw [map_add] <;> rfl
       map_smul' := by
         intro r b
         change (k (toConj (r • b))).1 = r • (k (toConj b)).1
         rw [baseReal, map_smul] <;>
           exact (RCLike.real_smul_eq_coe_smul (K := ℂ) r (k (toConj b)).1).symm } :
      BVec n →ₗ[ℝ] TVec n m)

def liftSecond (k : Lift n m) : BVec n →L[ℝ] TVec n m :=
  LinearMap.toContinuousLinearMap
    ({ toFun := fun b => ofConj (k (toConj b)).2
       map_add' := by
         intro b c
         change ofConj (k (toConj b + toConj c)).2 =
           ofConj (k (toConj b)).2 + ofConj (k (toConj c)).2
         rw [map_add] <;> rfl
       map_smul' := by
         intro r b
         change ofConj (k (toConj (r • b))).2 = r • ofConj (k (toConj b)).2
         rw [baseReal, map_smul]
         change ofConj ((r : ℂ) • (k (toConj b)).2) = _
         rw [ofConj_smul, show starRingEnd ℂ (r : ℂ) = (r : ℂ) by simp] <;>
           exact (RCLike.real_smul_eq_coe_smul (K := ℂ) r
             (ofConj (k (toConj b)).2)).symm } :
      BVec n →ₗ[ℝ] TVec n m)

/-- Smoothness of a connection in the two coordinate blocks of the
split complexified tangent bundle. -/
def SmoothLiftAt (H : TVec n m → Lift n m) (p : TVec n m) : Prop :=
  ContDiffAt ℝ ∞ (fun t => liftFirst (H t)) p ∧
  ContDiffAt ℝ ∞ (fun t => liftSecond (H t)) p

section Local

variable {p : TVec n m} {d : TVec n m → QOp n m}
  {H : TVec n m → Lift n m}

lemma inducedSmooth (hH : SmoothLiftAt H p)
    (hr : ∀ᶠ t in 𝓝 p, Represents (d t) (H t)) : CoeffSmooth d p := by
  have he : (fun t => coefficient (d t)) =ᶠ[𝓝 p]
      (fun t => liftFirst (H t)) := by
    refine hr.mono ?_
    intro t ht
    apply ContinuousLinearMap.ext
    intro b
    exact (common_components ht (standard_represents (d t)) (toConj b)).1.symm
  exact hH.1.congr_of_eventuallyEq he

lemma coordinateDerivative (W : Module.Basis (Fin m) ℂ (BVec m))
    (γ : Fin m) {g : TVec n m → BVec m} (hg : DifferentiableAt ℝ g p)
    (w : TVec n m) :
    fderiv ℝ (fun t => W.coord γ (g t)) p w =
      W.coord γ (fderiv ℝ g p w) := by
  let L : BVec m →L[ℝ] ℂ :=
    (LinearMap.toContinuousLinearMap (W.coord γ)).restrictScalars ℝ
  have he := L.hasFDerivAt.comp p hg.hasFDerivAt
  exact congrArg (fun F : TVec n m →L[ℝ] ℂ => F w) he.fderiv

/-- Evaluation on a pair of coordinate vectors. Differentiating the
fixed zero base component leaves precisely the derivative of the
vertical holomorphic lift column. -/
lemma basisColumn (hd : CoeffSmooth d p)
    (W : Module.Basis (Fin m) ℂ (BVec m)) (w : BVec m)
    (c : Base01 n) (g : TVec n m → BVec m)
    (h : (fun t => (standardLift (d t) c).1) =ᶠ[𝓝 p]
      (fun t => ((0 : BVec n), g t))) :
    columns hd (antiAxis (n := n) w) c =
      ∑ γ, barPartial w (fun t => W.coord γ (g t)) p •
        ((0 : BVec n), W γ) := by
  have hs : ContDiffAt ℝ ∞ (fun t => ((0 : BVec n), g t)) p :=
    (smooth_standard hd c).1.congr_of_eventuallyEq h.symm
  have hg : DifferentiableAt ℝ g p := hs.snd.differentiableAt (by simp)
  have hp := (hasFDerivAt_const (𝕜 := ℝ) (0 : BVec n) p).prodMk hg.hasFDerivAt
  have hder (u : TVec n m) :
      diffColumn d p c u = ((0 : BVec n), fderiv ℝ g p u) := by
    unfold diffColumn
    rw [h.fderiv_eq, hp.fderiv] <;> rfl
  let r := realC (antiAxis (n := n) w).1
  let s := imagC (antiAxis (n := n) w).1
  let z := fderiv ℝ g p r + I • fderiv ℝ g p s
  have hv : columns hd (antiAxis (n := n) w) c = ((0 : BVec n), z) := by
    change complexAction (diffColumn d p c) (antiAxis (n := n) w).1 = _
    simp only [complexAction_apply, hder]
    apply Prod.ext
    · change (0 : BVec n) + I • (0 : BVec n) = 0
      rw [smul_zero, add_zero]
    · rfl
  have hc (γ : Fin m) : W.repr z γ =
      barPartial w (fun t => W.coord γ (g t)) p := by
    change W.coord γ (fderiv ℝ g p r + I • fderiv ℝ g p s) =
      fderiv ℝ (fun t => W.coord γ (g t)) p r +
        I • fderiv ℝ (fun t => W.coord γ (g t)) p s
    rw [map_add, map_smul, coordinateDerivative W γ hg r,
      coordinateDerivative W γ hg s]
  let J : BVec m →ₗ[ℂ] TVec n m := LinearMap.inr ℂ (BVec n) (BVec m)
  have he := congrArg J (W.sum_repr z)
  simp only [map_sum, map_smul, hc] at he
  exact hv.trans he.symm

/-- Expand the two complex-linear arguments of the mixed tensor. -/
lemma expandColumns (hd : CoeffSmooth d p)
    (W : Module.Basis (Fin m) ℂ (BVec m))
    (E : Module.Basis (Fin n) ℂ (Base01 n))
    (Γ : Fin n → TVec n m → BVec m)
    (hΓ : ∀ j, (fun t => (standardLift (d t) (E j)).1) =ᶠ[𝓝 p]
      (fun t => ((0 : BVec n), Γ j t)))
    (a : vertical n m) (b : Base01 n) :
    columns hd a b =
      ∑ β, ∑ j, ∑ γ,
        (antiCoord W a β * E.coord j b *
          barPartial (W β) (fun t => W.coord γ (Γ j t)) p) •
            ((0 : BVec n), W γ) := by
  have ha : columns hd a b =
      ∑ β, antiCoord W a β • columns hd (antiAxis (W β)) b := by
    have he := congrArg ((columns hd).flip b) (expandAnti W a)
    simp only [map_sum, map_smul] at he
    exact he.symm
  have hb (β : Fin m) : columns hd (antiAxis (W β)) b =
      ∑ j, E.coord j b • columns hd (antiAxis (W β)) (E j) := by
    have he := congrArg (columns hd (antiAxis (W β))) (E.sum_repr b)
    simp only [map_sum, map_smul] at he
    exact he.symm
  have hc (β : Fin m) (j : Fin n) :=
    basisColumn hd W (W β) (E j) (Γ j) (hΓ j)
  rw [ha]
  simp only [hb, hc, Finset.smul_sum, smul_smul, mul_assoc]

/-- The derivative of the vertical field stays conjugate vertical.
The graph differentiation lemma q_dField removes the derivative of the
base coefficients and the conjugate vertical part of the lift. -/
lemma bracketColumn (hd : CoeffSmooth d p)
    (hr : ∀ᶠ t in 𝓝 p, Represents (d t) (H t))
    (A : TVec n m → vertical n m) (v : TVec n m → Base01 n)
    (hA : FieldSmooth (fun t => (A t).1) p)
    (hY : FieldSmooth (fun t => H t (v t)) p) :
    qD (d p) (lieC (fun t => (A t).1) (fun t => H t (v t)) p) =
      qD (d p) (frontIn (columns hd (A p) (v p))) := by
  have ha : ∀ᶠ t in 𝓝 p, (A t).1 ∈ vertical n m :=
    Filter.Eventually.of_forall fun t => (A t).2
  have hy : ∀ᶠ t in 𝓝 p, H t (v t) ∈ plane (d t) :=
    hr.mono fun t ht => (representative_data ht (v t)).2.2
  have hb : barProj (H p (v p)) = v p :=
    (representative_data hr.self_of_nhds (v p)).2.1
  have hz : qD (d p) (dField (fun t => (A t).1) p (H p (v p))) = 0 :=
    quotient_zero (vertical_plane (d p)
      (dField_vertical hA ha (H p (v p))))
  unfold lieC
  rw [map_sub, hz, sub_zero, q_dField hd hY hy, hb] <;> rfl

/-- The calculation on an arbitrary adapted coordinate germ. It requires
no atlas or transition assumptions. The connection can have any smooth
conjugate vertical component, as verified by blocksRepresent. -/
lemma coordinatesAt (hH : SmoothLiftAt H p)
    (hr : ∀ᶠ t in 𝓝 p, Represents (d t) (H t))
    (E : Module.Basis (Fin n) ℂ (Base01 n))
    (W : Module.Basis (Fin m) ℂ (BVec m))
    (Γ : Fin n → TVec n m → BVec m)
    (hΓ : ∀ᶠ t in 𝓝 p, ∀ j : Fin n,
      (H t (E j)).1 = ((0 : BVec n), Γ j t))
    (A : TVec n m → vertical n m) (v : TVec n m → Base01 n)
    (hA : FieldSmooth (fun t => (A t).1) p)
    (hv : ContDiffAt ℝ ∞ (fun t => ofConj (v t)) p) :
    qD (d p) (lieC (fun t => (A t).1) (fun t => H t (v t)) p) =
      ∑ β, ∑ j, ∑ γ,
        (antiCoord W (A p) β * E.coord j (v p) *
          barPartial (W β) (fun t => W.coord γ (Γ j t)) p) •
            qD (d p) (frontIn ((0 : BVec n), W γ)) := by
  have hd : CoeffSmooth d p := inducedSmooth (d := d) hH hr
  have he (j : Fin n) :
      (fun t => (standardLift (d t) (E j)).1) =ᶠ[𝓝 p]
        (fun t => ((0 : BVec n), Γ j t)) := by
    refine (hr.and hΓ).mono ?_
    intro t ht
    exact (common_components ht.1 (standard_represents (d t)) (E j)).1.symm.trans
      (ht.2 j)
  have hY : FieldSmooth (fun t => H t (v t)) p := by
    constructor
    · exact hH.1.clm_apply hv
    · exact hH.2.clm_apply hv
  have hq := bracketColumn (d := d) (p := p) (H := H) hd hr A v hA hY
  have hsum := expandColumns hd W E Γ he (A p) (v p)
  rw [hsum] at hq
  simp only [map_sum, map_smul] at hq
  exact hq

end Local

variable {X : Type u} {S : Type v} [TopologicalSpace X] [TopologicalSpace S]
  [ChartedSpace (BVec n) S] [IsManifold 𝓘(ℂ, BVec n) ∞ S]
  {f : X → S}

/-- The coordinate calculation in the proof of Lemma 2.9.
E is the conjugate base coordinate frame and W the holomorphic fiber
coordinate frame. The hypothesis hΓ writes the holomorphic block of
H(E j) as (0,Γ j). Its conjugate block remains unrestricted apart from
the connection and inducing conditions. The scalar coefficient Γ^γ_j
is W.coord γ (Γ j t). The two section coefficients are recovered from
their actual values at the point, so no choice of extensions enters
the formula. The atlas specialization follows from the unrestricted
local calculation coordinatesAt. -/
lemma verticalCoordinateComponents
    (C : Frames n m f) (D : X → X → QOp n m) (_hD : IsOperator C D)
    (i x : X) (hx : x ∈ (C.t i).source)
    (E : Module.Basis (Fin n) ℂ (Base01 n))
    (W : Module.Basis (Fin m) ℂ (BVec m))
    (H : TVec n m → Lift n m) (hH : SmoothLiftAt H (C.t i x))
    (hr : ∀ᶠ t in 𝓝 (C.t i x), Represents (chartOp C D i t) (H t))
    (Γ : Fin n → TVec n m → BVec m)
    (hΓ : ∀ᶠ t in 𝓝 (C.t i x), ∀ j : Fin n,
      (H t (E j)).1 = ((0 : BVec n), Γ j t)) :
    LinearIndependent ℂ (fun γ : Fin m =>
      qD (D i x) (frontIn ((0 : BVec n), W γ))) ∧
    ∀ (A : TVec n m → vertical n m) (v : TVec n m → Base01 n),
      FieldSmooth (fun t => (A t).1) (C.t i x) →
      ContDiffAt ℝ ∞ (fun t => ofConj (v t)) (C.t i x) →
      qD (D i x) (lieC (fun t => (A t).1)
        (fun t => H t (v t)) (C.t i x)) =
        ∑ β, ∑ j, ∑ γ,
          (antiCoord W (A (C.t i x)) β * E.coord j (v (C.t i x)) *
            barPartial (W β) (fun t => W.coord γ (Γ j t)) (C.t i x)) •
              qD (D i x) (frontIn ((0 : BVec n), W γ)) := by
  refine ⟨independentClasses (D i x) W, ?_⟩
  intro A v hA hv
  let p := C.t i x
  let d := chartOp C D i
  have hdx : d p = D i x := by
    change D i ((C.t i).symm (C.t i x)) = D i x
    rw [(C.t i).left_inv hx]
  rw [← hdx]
  exact coordinatesAt (d := d) (p := p) (H := H) hH hr E W Γ hΓ A v hA hv

end NzLean.ComplexGeometry.MixedBracketInAdaptedCoordinates

end
