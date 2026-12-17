import ComplexFiberBundle.Geometry.KahlerFibrations.ReductionQuotientAtlas
import ComplexFiberBundle.Geometry.KahlerFibrations.ReductionConnection
import Batteries.Tactic.OpenPrivate
import ComplexFiberBundle.Geometry.ChernConnections.AssociatedChernConnection
import ComplexFiberBundle.Geometry.ChernConnections.AssociatedFiberwiseHolomorphicity
import ComplexFiberBundle.Geometry.ChernConnections.ChernCouplingTypeOneOne

noncomputable section
open Set Filter
open scoped Topology ContDiff Manifold
open NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.ChernConnection
open NonlinearHodge.PaperGeometry.RelativeSymplectic (Form)
open NzLean.RelativelyKahlerFibrations.Lemma426
open NzLean.RelativelyKahlerFibrations.Corollary427
open NzLean.RelativelyKahlerFibrations.DescendedCurvatureFormula
open NzLean.RelativelyKahlerFibrations.ChernCouplingTypeOneOne
open ComplexFiberBundle.Geometry.ChernConnections.Assoc423

namespace ComplexFiberBundle.Geometry.KahlerFibrations.Coupling

open Reduction

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000


open private frameInjective frameOnto frameCoordinate from ComplexFiberBundle.Geometry.ChernConnections.AssociatedFiberwiseHolomorphicity
open private coupling_vertical secondAxis underlyingDerivative fiberSlice from ComplexFiberBundle.Geometry.ChernConnections.EqualityOfInducedConnections

variable {S H P Y X : ComplexManifold.{0}}
  [Group H.carrier] [MulAction H.carrier Y.carrier]
  {K J D R : Type}
  [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
  [Group J] [TopologicalSpace J] [ChartedSpace K J]
  [T2Space J] [SecondCountableTopology J] [LieGroup 𝓘(ℝ,K) ∞ J]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [TopologicalSpace R] [ChartedSpace D R]
  [T2Space R] [SecondCountableTopology R] [IsManifold 𝓘(ℝ,D) ∞ R]
  {π : PrincipalAtlas ℂ S.model H.model P.model S.carrier H.carrier P.carrier}
  {i : Reduction.WeakReduction π J K D R}
  {Q : AssociatedQuotient π Y.model X.model Y.carrier X.carrier}

local instance underlyingReal (M : ComplexManifold.{0}) :
    IsManifold 𝓘(ℝ,M.model) ∞ M.carrier := realManifold M

open private associatedD horizontalImage curvature11 liftsAt killedPair sliceMD
  from ComplexFiberBundle.Geometry.ChernConnections.ChernCouplingTypeOneOne

/-- Hamiltonian action of a Lie subgroup. Only its homomorphism into
the automorphism group occurs in the moment map equations. -/
structure HamiltonianData {K J G : Type} [NormedAddCommGroup K] [NormedSpace ℝ K]
    [Group J] [TopologicalSpace J] [ChartedSpace K J] [Group G]
    (κ : J →* G) (V Y : Type) [NormedAddCommGroup V] [NormedSpace ℂ V]
    [TopologicalSpace Y] [ChartedSpace V Y] [MulAction G Y] where
  form : Y → Form V
  smoothClosed : SmoothClosed form
  type11 : ∀ (y : Y) (u v : V),
    form y (Complex.I • u) (Complex.I • v) = form y u v
  positive : ∀ (y : Y) (u : V), u ≠ 0 → 0 < form y u (Complex.I • u)
  invariant : ∀ (k : J) (y : Y) (u v : V),
    form (κ k • y)
      (tangentD ℝ V V (fun z : Y => κ k • z) y u)
      (tangentD ℝ V V (fun z : Y => κ k • z) y v) = form y u v
  moment : Y → K →L[ℝ] ℝ
  smoothMoment : ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,(K →L[ℝ] ℝ)) ∞ moment
  equivariant : ∀ (k : J) (y : Y) (ξ : K),
    moment (κ k • y) ξ =
      moment y (tangentD ℝ K K (fun h : J => k⁻¹ * h * k) 1 ξ)
  hamiltonian : ∀ (y : Y) (ξ : K) (w : V),
    tangentD ℝ V ℝ (fun z : Y => moment z ξ) y w =
      form y (tangentD ℝ K V (fun k : J => κ k • y) 1 ξ) w

omit [FiniteDimensional ℝ K] [T2Space J] [SecondCountableTopology J] [LieGroup 𝓘(ℝ,K) ∞ J]
    [FiniteDimensional ℝ D] [T2Space R] [SecondCountableTopology R] [IsManifold 𝓘(ℝ,D) ∞ R] in
private theorem axis (Q : AssociatedQuotient π Y.model X.model Y.carrier X.carrier)
    (i : WeakReduction π J K D R) (r : R) (y : Y.carrier) (v : Y.model) :
    productD ℝ D Y.model X.model (reductionMap Q i) r y (0,v) =
      tangentD ℂ Y.model X.model (fun z : Y.carrier => Q.q (i.inc r,z)) y v := by
  have h : ContMDiff ((𝓘(ℝ,D)).prod (𝓘(ℝ,Y.model))) 𝓘(ℝ,X.model) ∞ (reductionMap Q i) :=
    Q.smoothQ.comp ((i.smooth.comp contMDiff_fst).prodMk contMDiff_snd)
  have hq := (h (r,y)).mdifferentiableAt (by simp)
  exact ((secondAxis hq).2 v).trans (underlyingDerivative (fiberSlice Q (i.inc r) y) v)

omit [FiniteDimensional ℝ K] [T2Space J] [SecondCountableTopology J] [LieGroup 𝓘(ℝ,K) ∞ J]
    [FiniteDimensional ℝ D] [T2Space R] [SecondCountableTopology R] [IsManifold 𝓘(ℝ,D) ∞ R] in
private theorem representative (Q : AssociatedQuotient π Y.model X.model Y.carrier X.carrier)
    (i : WeakReduction π J K D R) (x : X.carrier) :
    ∃ r : R, ∃ y : Y.carrier, Q.q (i.inc r,y) = x := by
  obtain ⟨_,σ,_,_,hs,hσ,_⟩ := i.bundle.frames (Q.f x)
  let r := σ (Q.f x)
  have hp : Q.f x = π.proj (i.inc r) := ((i.over r).trans (hσ _ hs).1).symm
  obtain ⟨y,hy⟩ := frameOnto Q (i.inc r) x hp
  exact ⟨r,y,hy⟩

/-- Differentiate the identity k k⁻¹ = 1 in the chosen identity chart. -/
private theorem inverse_derivative
    {F L : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [Group L]
    [TopologicalSpace L] [ChartedSpace F L] [LieGroup 𝓘(ℝ,F) ∞ L] (v : F) :
    tangentD ℝ F F (fun k : L => k⁻¹) 1 v = -v := by
  let I := 𝓘(ℝ,F)
  let mul := fun p : L × L => p.1 * p.2
  let T : F × F →L[ℝ] F := mfderiv (I.prod I) I mul (1,1)
  have hM : MDifferentiable (I.prod I) I mul :=
    (contMDiff_mul I ∞).mdifferentiable (by simp)
  have hid : MDifferentiableAt I I (id : L → L) 1 := mdifferentiableAt_id
  have h₁ : MDifferentiableAt I I (fun _ : L => (1 : L)) 1 := mdifferentiableAt_const
  have hleft (u : F) : T (u,0) = u := by
    have e := mfderiv_comp (1 : L) (hM _) (hid.prodMk h₁)
    rw [show mul ∘ (fun k : L => (id k,1)) = id from funext fun k => mul_one k,
      mfderiv_prodMk hid h₁, mfderiv_id, mfderiv_const] at e
    exact (congrArg (fun f : F →L[ℝ] F => f u) e).symm
  have hright (u : F) : T (0,u) = u := by
    have e := mfderiv_comp (1 : L) (hM _) (h₁.prodMk hid)
    rw [show mul ∘ (fun k : L => (1,id k)) = id from funext fun k => one_mul k,
      mfderiv_prodMk h₁ hid, mfderiv_id, mfderiv_const] at e
    exact (congrArg (fun f : F →L[ℝ] F => f u) e).symm
  have hi := ((contMDiff_inv I ∞ (1:L)).mdifferentiableAt (by simp))
  have e := mfderiv_comp (1 : L) (hM _) (hid.prodMk hi)
  rw [show mul ∘ (fun k : L => (id k,k⁻¹)) = (fun _ => 1) from funext fun k => mul_inv_cancel k,
    mfderiv_prodMk hid hi, mfderiv_id, mfderiv_const] at e
  simp only [id_eq] at e
  let u := tangentD ℝ F F (fun k : L => k⁻¹) 1 v
  let K₀ : L → F × F →L[ℝ] F := fun a => mfderiv (I.prod I) I mul (1,a)
  have heq : K₀ (1:L)⁻¹ = T := congrArg K₀ (show (1:L)⁻¹ = 1 by simp)
  have hzero : T (v,u) = 0 := by
    rw [← heq]
    exact (congrArg (fun f : F →L[ℝ] F => f v) e).symm
  rw [show (v,u) = (v,0) + ((0,u) : F × F) by simp, map_add, hleft, hright] at hzero
  exact eq_neg_of_add_eq_zero_left ((add_comm u v).trans hzero)

omit [FiniteDimensional ℝ K] [T2Space J] [SecondCountableTopology J]
    [FiniteDimensional ℝ D] [T2Space R] [SecondCountableTopology R] [IsManifold 𝓘(ℝ,D) ∞ R] in
private theorem moment_inverted
    (Q : AssociatedQuotient π Y.model X.model Y.carrier X.carrier)
    (M : HamiltonianData (K := K) i.hom Y.model Y.carrier)
    (y : Y.carrier) (ξ : K) (w : Y.model) :
    tangentD ℝ Y.model ℝ (fun z => M.moment z ξ) y w =
      -(M.form y (tangentD ℝ K Y.model (fun k : J => i.hom (k⁻¹) • y) 1 ξ) w) := by
  let f := fun k : J => i.hom k • y
  have hf : ContMDiff 𝓘(ℝ,K) 𝓘(ℝ,Y.model) ∞ f :=
    (group_action_smooth Q).comp (i.homSmooth.prodMk contMDiff_const)
  have hi := ((contMDiff_inv 𝓘(ℝ,K) ∞) (1:J)).mdifferentiableAt (by simp)
  have he := mfderiv_comp (1 : J) ((hf _).mdifferentiableAt (by simp)) hi

  rw [M.hamiltonian]
  change M.form y (tangentD ℝ K Y.model f 1 ξ) w =
    -(M.form y (mfderiv 𝓘(ℝ,K) 𝓘(ℝ,Y.model) (f ∘ (fun k : J => k⁻¹)) 1 ξ) w)
  rw [he]
  change _ = -(M.form y (tangentD ℝ K Y.model f ((1:J)⁻¹)
    (tangentD ℝ K K (fun k : J => k⁻¹) 1 ξ)) w)
  rw [inv_one,inverse_derivative, map_neg, map_neg, neg_apply, neg_neg]

/-- The pullback in a reduced frame uses the differential of the
actual fiber inclusion into X. -/
def frameForm (Q : AssociatedQuotient π Y.model X.model Y.carrier X.carrier)
    (θ : X.carrier → Form X.model) (p : P.carrier) (y : Y.carrier) : Form Y.model :=
  let j := fun z : Y.carrier => Q.q (p,z)
  let d := (tangentD ℂ Y.model X.model j y).restrictScalars ℝ
  (θ (j y)).bilinearComp d d

/-- A coupling form is characterized on arbitrary pairs of product tangents. -/
def PullsBack (Q : AssociatedQuotient π Y.model X.model Y.carrier X.carrier)
    (i : WeakReduction π J K D R) (AK : PrincipalConnection i.bundle)
    (M : HamiltonianData (K := K) i.hom Y.model Y.carrier) (θ : X.carrier → Form X.model) : Prop :=
  ∀ (r : R) (y : Y.carrier) (a b : D × Y.model),
    θ (reductionMap Q i (r,y))
      (productD ℝ D Y.model X.model (reductionMap Q i) r y a)
      (productD ℝ D Y.model X.model (reductionMap Q i) r y b) =
    symplecticCoupling AK.form M.moment M.form r y a b

omit [FiniteDimensional ℝ K] [T2Space J] [SecondCountableTopology J] [LieGroup 𝓘(ℝ,K) ∞ J]
    [FiniteDimensional ℝ D] [T2Space R] [SecondCountableTopology R] [IsManifold 𝓘(ℝ,D) ∞ R] in
theorem PullsBack.frame {AK : PrincipalConnection i.bundle}
    {M : HamiltonianData (K := K) i.hom Y.model Y.carrier} {θ : X.carrier → Form X.model}
    (h : PullsBack Q i AK M θ) (r : R) :
    frameForm Q θ (i.inc r) = M.form := by
  funext y
  ext v w
  have he := h r y (0,v) (0,w)
  rw [axis,axis,coupling_vertical] at he
  exact he

omit [FiniteDimensional ℝ K] [T2Space J] [SecondCountableTopology J] [LieGroup 𝓘(ℝ,K) ∞ J]
    [FiniteDimensional ℝ D] [T2Space R] [SecondCountableTopology R] [IsManifold 𝓘(ℝ,D) ∞ R] in
theorem PullsBack.positive {AK : PrincipalConnection i.bundle}
    {M : HamiltonianData (K := K) i.hom Y.model Y.carrier} {θ : X.carrier → Form X.model}
    (h : PullsBack Q i AK M θ) (x : X.carrier) (v : X.model)
    (hv : tangentD ℂ X.model S.model Q.f x v = 0) (hn : v ≠ 0) :
    0 < θ x v (Complex.I • v) := by
  obtain ⟨r,y,rfl⟩ := representative Q i x
  let p := i.inc r
  let j := fun z : Y.carrier => Q.q (p,z)
  let d := tangentD ℂ Y.model X.model j y
  obtain ⟨w,hw⟩ := (frameCoordinate Q p y).2 v hv
  have hi : MDifferentiableAt 𝓘(ℂ,Y.model) 𝓘(ℂ,Y.model) (id : Y.carrier → Y.carrier) y :=
    mdifferentiableAt_id
  have hc : MDifferentiableAt 𝓘(ℂ,Y.model) 𝓘(ℂ,P.model) (fun _ : Y.carrier => p) y :=
    mdifferentiableAt_const
  have he := mfderiv_comp y (Q.holQ _) (hc.prodMk hi)
  rw [mfderiv_prodMk hc hi, mfderiv_id, mfderiv_const] at he
  have hw' : d w = v := (congrArg (fun l : Y.model →L[ℂ] X.model => l w) he).trans hw
  have hw0 : w ≠ 0 := by
    intro e
    exact hn (hw'.symm.trans (e ▸ map_zero d))
  have hp := M.positive y w hw0
  rw [← h.frame r] at hp
  change 0 < θ (Q.q (p,y)) (d w) (d (Complex.I • w)) at hp
  rw [map_smul, hw'] at hp
  exact hp


/-- Compatibility of the two connection forms on the reduction. -/
def Restricted (i : WeakReduction π J K D R) (A : PrincipalConnection π)
    (AK : PrincipalConnection i.bundle) : Prop :=
  ∀ r v, A.form (i.inc r) (i.di r v) = i.dhom (AK.form r v)

variable [LieGroup 𝓘(ℂ,H.model) ∞ H.carrier]

omit [FiniteDimensional ℝ K] [T2Space J] [SecondCountableTopology J]
    [FiniteDimensional ℝ D] [T2Space R] [SecondCountableTopology R] in
/-- Descend the explicit differential form, and identify horizontal
and vertical representatives for the complex structure. Only injectivity
of the real and imaginary tangent splitting is used in the type argument. -/
theorem descent_in_atlases
    (Q : AssociatedQuotient π Y.model X.model Y.carrier X.carrier)
    (i : WeakReduction π J K D R) (hsplit : i.split) (A : PrincipalConnection π)
    (AK : PrincipalConnection i.bundle) (hA : Restricted i A AK)
    (M : HamiltonianData (K := K) i.hom Y.model Y.carrier) :
    ∃ η : RelativeKahlerOn Q, PullsBack Q i AK M η.form ∧
      ∀ θ, PullsBack Q i AK M θ → θ = η.form := by
  let : ChartedSpace (D × Y.model) (R × Y.carrier) := prodChartedSpace D R Y.model Y.carrier
  let : ChartedSpace (P.model × Y.model) (P.carrier × Y.carrier) :=
    prodChartedSpace P.model P.carrier Y.model Y.carrier
  obtain ⟨q,hq,hqa⟩ := reduced_quotient_atlas Q i
  let ρ := fun (k : J) (y : Y.carrier) => i.hom k • y
  have ho (y : Y.carrier) : ρ 1 y = y := by simp [ρ]
  have hm (k l : J) (y : Y.carrier) : ρ (k*l) y = ρ k (ρ l y) := by
    simp only [ρ,map_mul,mul_smul]
  have hs : ContMDiff ((𝓘(ℝ,Y.model)).prod (𝓘(ℝ,K))) 𝓘(ℝ,Y.model) ∞
      (fun z : Y.carrier × J => ρ (z.2⁻¹) z.1) :=
    (group_action_smooth Q).comp
      ((i.homSmooth.comp ((contMDiff_inv 𝓘(ℝ,K) ∞).comp contMDiff_snd)).prodMk contMDiff_fst)
  have hh (k : J) : MDifferentiable 𝓘(ℂ,Y.model) 𝓘(ℂ,Y.model) (ρ k) :=
    Q.actionHol.comp (mdifferentiable_const.prodMk mdifferentiable_id)
  have he (k : J) (y : Y.carrier) (ξ : K) :
      M.moment (ρ (k⁻¹) y) (tangentD ℝ K K (fun j : J => k⁻¹ * j * k) 1 ξ) = M.moment y ξ := by
    rw [← M.equivariant k (ρ (k⁻¹) y) ξ]
    simp [ρ]
  obtain ⟨θ,hc,hpull,hunique,formula⟩ :=
    descended_curvature_formula AK ρ ho hm hs hh M.form M.smoothClosed
      M.type11 M.positive M.invariant M.moment M.smoothMoment he (moment_inverted Q M) q hqa
  have htype (x : X.carrier) (v w : X.model) :
      θ x (Complex.I • v) (Complex.I • w) = θ x v w := by
    obtain ⟨⟨r,y⟩,rfl,hsurj⟩ := liftsAt q x
    let d := tangentD ℝ (D × Y.model) X.model q.proj (r,y)
    have hi := i.smooth.mdifferentiable (by simp)
    have hcomp : ∀ p u, i.dhom (AK.form p u) =
        A.form (i.inc p) (tangentD ℝ D P.model i.inc p u) := fun p u => (hA p u).symm
    have hor := horizontalImage A AK i.inc hi i.over i.dhom hcomp r
    have hJ (b : S.model) : tangentD ℝ D P.model i.inc r (AK.horizontal r (Complex.I • b)) =
        Complex.I • tangentD ℝ D P.model i.inc r (AK.horizontal r b) := by
      rw [hor, hor, map_smul]
    have hF := curvature11 A AK i.inc i.smooth i.dhom hcomp hsplit.1 r hJ
    have hQ : MDifferentiable 𝓘(ℂ,P.model × Y.model) 𝓘(ℂ,X.model) Q.q := by
      rw [modelWithCornersSelf_prod]
      exact Q.holQ
    have dq (a : D) (u : Y.model) : d (a,u) =
        tangentD ℂ (P.model × Y.model) X.model Q.q (i.inc r,y)
          (tangentD ℝ D P.model i.inc r a,u) :=
      associatedD (V := Y.model) (W := X.model) i.inc hi q.proj Q.q
        (by intro p z; rw [hq]; rfl) (q.regularProj.mdifferentiable (by simp)) hQ r y a u
    have Jq (b : S.model) (u : Y.model) :
        d (AK.horizontal r (Complex.I • b),Complex.I • u) =
          Complex.I • d (AK.horizontal r b,u) := by
      rw [dq, dq, hJ]
      exact map_smul (tangentD ℂ (P.model × Y.model) X.model Q.q (i.inc r,y)) Complex.I
        (tangentD ℝ D P.model i.inc r (AK.horizontal r b),u)
    let f : J → R := fun k => i.bundle.act (r,k)
    let g : J → Y.carrier := fun k => ρ (k⁻¹) y
    have hf : MDifferentiableAt 𝓘(ℝ,K) 𝓘(ℝ,D) f 1 :=
      sliceMD (𝕜 := ℝ) (D := D) (E := K) (F := D) i.bundle.act i.bundle.regularAct r 1
    have hg : MDifferentiableAt 𝓘(ℝ,K) 𝓘(ℝ,Y.model) g 1 :=
      sliceMD (𝕜 := ℝ) (D := Y.model) (E := K) (F := Y.model)
        (fun z : Y.carrier × J => ρ (z.2⁻¹) z.1) hs y 1
    have hf1 : f 1 = r := i.bundle.rightOne r
    have hg1 : g 1 = y := by unfold g; rw [inv_one,ho]
    have orbit (k : J) : q.proj (f k,g k) = q.proj (r,y) := by
      have he := q.over (r,y) k
      rw [hqa] at he
      exact he
    have ker (ξ : K) : d (tangentD ℝ K D f 1 ξ,tangentD ℝ K Y.model g 1 ξ) = 0 := by
      have h := killedPair (W := X.model) (X := X.carrier) hf hg q.proj
        (q.regularProj.mdifferentiable (by simp)) (q.proj (r,y)) orbit ξ
      rw [hf1,hg1] at h
      exact h
    have represent (a : X.model) : ∃ b u, d (AK.horizontal r b,u) = a := by
      obtain ⟨⟨t,u⟩,et⟩ := hsurj a
      let ξ := AK.form r t
      let t₀ := t - tangentD ℝ K D f 1 ξ
      let u₀ := u - tangentD ℝ K Y.model g 1 ξ
      have ht : AK.form r t₀ = 0 := by
        unfold t₀ f ξ
        rw [map_sub, AK.reproduces, sub_self]
      have elim := AK.decompose r t₀
      rw [ht, map_zero, add_zero] at elim
      refine ⟨tangentD ℝ D S.model i.bundle.proj r t₀,u₀,?_⟩
      rw [elim]
      change d ((t,u) - (tangentD ℝ K D f 1 ξ,tangentD ℝ K Y.model g 1 ξ)) = a
      rw [map_sub,ker,sub_zero]
      exact et
    have value (b c : S.model) (u z : Y.model) :
        θ (q.proj (r,y)) (d (AK.horizontal r b,u)) (d (AK.horizontal r c,z)) =
          M.form y u z - M.moment y (horizontalCurvature AK r (AK.horizontal r b) (AK.horizontal r c)) := by
      simpa only [AK.kills,map_zero,sub_zero] using
        formula r y (AK.horizontal r b) (AK.horizontal r c) u z
    obtain ⟨b,u,hv⟩ := represent v
    obtain ⟨c,z,hw⟩ := represent w
    rw [← hv, ← hw, ← Jq b u, ← Jq c z,
      value (Complex.I • b) (Complex.I • c) (Complex.I • u) (Complex.I • z),
      value b c u z, M.type11 y u z, hF b c]
  rw [hq] at hpull hunique
  have hp : PullsBack Q i AK M θ := hpull
  exact ⟨⟨θ,hc,htype,hp.positive⟩,hp,hunique⟩

end ComplexFiberBundle.Geometry.KahlerFibrations.Coupling
end
