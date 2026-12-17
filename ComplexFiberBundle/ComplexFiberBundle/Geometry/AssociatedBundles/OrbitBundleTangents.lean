import ComplexFiberBundle.Geometry.AssociatedBundles.HolomorphicQuotientCharts

noncomputable section
open Filter Set
open scoped Manifold ContDiff Topology Classical
open NonlinearHodge NonlinearHodge.PaperGeometry
open NzLean.Arithmetic.AssociatedTau
open NzLean.ComplexGeometry.HolomorphicTau

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

namespace ComplexFiberBundle.Geometry.AssociatedBundles.EffectiveLifts

universe u

/- Li–Sheng, arXiv:2602.13838v3, associated bundles, Corollary 3.8.
   We form the two orbit spaces and their product charts. A tangent
   vector is a compatible family of product-chart tangent vectors.
   Evaluation in every chart is proved bijective. -/

variable {S G P : ComplexManifold.{u}} [Group G.carrier]
variable (B : NzLean.ComplexGeometry.HolomorphicTau.Principal S G P)

private theorem recoverPoint (i s : S.carrier) (hi : s ∈ B.domain i)
    (p : PrincipalFiber B s) :
    B.right (B.lift i s) (B.label i p.val) = p.val := by
  have h := B.right_label i p.val (by rw [p.property]; exact hi)
  rw [p.property] at h
  exact h

private theorem labelMul (i s : S.carrier) (hi : s ∈ B.domain i)
    (p : PrincipalFiber B s) (g : G.carrier) :
    B.label i (B.right p.val g) = B.label i p.val * g := by
  calc
    _ = B.label i (B.right (B.right (B.lift i s) (B.label i p.val)) g) := by
      rw [recoverPoint B i s hi p]
    _ = _ := by rw [B.right_mul,B.label_right i s hi]

private theorem frameDifference (i s : S.carrier) (hi : s ∈ B.domain i)
    (p w : PrincipalFiber B s) :
    B.right p.val ((B.label i p.val)⁻¹ * B.label i w.val) = w.val := by
  calc
    _ = B.right (B.right (B.lift i s) (B.label i p.val))
        ((B.label i p.val)⁻¹ * B.label i w.val) := by
      rw [recoverPoint B i s hi p]
    _ = w.val := by
      rw [B.right_mul,← mul_assoc,mul_inv_cancel,one_mul,recoverPoint B i s hi w]

private theorem crossLabels (i j s : S.carrier) (hi : s ∈ B.domain i)
    (hj : s ∈ B.domain j) (p : PrincipalFiber B s) :
    B.label i p.val = B.label i (B.lift j s) * B.label j p.val := by
  calc
    _ = B.label i (B.right (B.lift j s) (B.label j p.val)) := by
      rw [recoverPoint B j s hj p]
    _ = _ := labelMul B i s hi (origin B j s hj) (B.label j p.val)

def baseChange (i j s : S.carrier) : G.carrier := B.label i (B.lift j s)

theorem baseHol (i j s : S.carrier) (hi : s ∈ B.domain i) (hj : s ∈ B.domain j) :
    Regular S G s (baseChange B i j s) (baseChange B i j) :=
  regularThrough (M := S) (N := P) (T := G) (x := s)
    (f := B.lift j) (k := B.label i) (B.lift_hol j s hj)
    (B.label_hol i (B.lift j s) (by rw [B.lift_proj j s hj]; exact hi))

theorem baseSelf (i s : S.carrier) (hi : s ∈ B.domain i) :
    baseChange B i i s = 1 := by
  have h := B.label_right i s hi 1
  rw [B.right_one] at h
  exact h

theorem baseChain (i j k s : S.carrier) (hi : s ∈ B.domain i)
    (hj : s ∈ B.domain j) (hk : s ∈ B.domain k) :
    baseChange B i k s = baseChange B i j s * baseChange B j k s :=
  crossLabels B i j s hi hj (origin B k s hk)

/-- Orbit relation for (p,y) ↦ (p·g,g⁻¹·y). -/
def pairOrbit (Y : ComplexManifold.{u}) [MulAction G.carrier Y.carrier]
    (s : S.carrier) : Setoid (PrincipalFiber B s × Y.carrier) where
  r u w := ∃ g : G.carrier, B.right u.1.val g = w.1.val ∧ g • w.2 = u.2
  iseqv := {
    refl := fun u => ⟨1,B.right_one u.1.val,one_smul G.carrier u.2⟩
    symm := by
      rintro u w ⟨g,hp,hy⟩
      refine ⟨g⁻¹,?_,?_⟩
      · rw [← hp,B.right_mul,mul_inv_cancel,B.right_one]
      · rw [← hy,← mul_smul,inv_mul_cancel,one_smul]
    trans := by
      rintro u w z ⟨g,hp,hy⟩ ⟨k,hq,hz⟩
      refine ⟨g*k,?_,?_⟩
      · rw [← B.right_mul,hp,hq]
      · rw [mul_smul,hz,hy]
  }

/-- Principal fibers modulo the entire action kernel. -/
def kernelOrbit (Y : ComplexManifold.{u}) [MulAction G.carrier Y.carrier]
    (s : S.carrier) : Setoid (PrincipalFiber B s) where
  r p w := ∃ g : G.carrier, B.right p.val g = w.val ∧ ∀ y : Y.carrier, g • y = y
  iseqv := {
    refl := fun p => ⟨1,B.right_one p.val,fun y => one_smul G.carrier y⟩
    symm := by
      rintro p w ⟨g,hp,hg⟩
      refine ⟨g⁻¹,?_,?_⟩
      · rw [← hp,B.right_mul,mul_inv_cancel,B.right_one]
      · intro y
        calc
          g⁻¹ • y = g⁻¹ • (g • y) := by rw [hg y]
          _ = y := by rw [← mul_smul,inv_mul_cancel,one_smul]
    trans := by
      rintro p w z ⟨g,hp,hg⟩ ⟨k,hq,hk⟩
      refine ⟨g*k,?_,?_⟩
      · rw [← B.right_mul,hp,hq]
      · intro y
        rw [mul_smul,hk y,hg y]
  }

def associatedChart (Y : ComplexManifold.{u}) [MulAction G.carrier Y.carrier]
    (i s : S.carrier) (hi : s ∈ B.domain i) :
    Quotient (pairOrbit B Y s) ≃ Y.carrier :=
  let c : Quotient (pairOrbit B Y s) → Y.carrier :=
    Quotient.lift (fun u : PrincipalFiber B s × Y.carrier => B.label i u.1.val • u.2)
      (by
        rintro u w ⟨g,hp,hy⟩
        rw [← hp,labelMul B i s hi u.1 g,mul_smul,hy])
  Equiv.ofBijective c (by
    constructor
    · intro x z
      refine Quotient.inductionOn₂ x z ?_
      intro u w he
      change B.label i u.1.val • u.2 = B.label i w.1.val • w.2 at he
      apply Quotient.sound
      refine ⟨(B.label i u.1.val)⁻¹ * B.label i w.1.val,
        frameDifference B i s hi u.1 w.1,?_⟩
      rw [mul_smul,← he,← mul_smul,inv_mul_cancel,one_smul]
    · intro y
      refine ⟨Quotient.mk (pairOrbit B Y s) (origin B i s hi,y),?_⟩
      change B.label i (B.lift i s) • y = y
      have hl := B.label_right i s hi 1
      rw [B.right_one] at hl
      rw [hl,one_smul])

theorem associatedChange (Y : ComplexManifold.{u}) [MulAction G.carrier Y.carrier]
    (i j s : S.carrier) (hi : s ∈ B.domain i) (hj : s ∈ B.domain j)
    (x : Quotient (pairOrbit B Y s)) :
    associatedChart B Y i s hi x = baseChange B i j s • associatedChart B Y j s hj x := by
  refine Quotient.inductionOn x ?_
  intro u
  change B.label i u.1.val • u.2 =
    B.label i (B.lift j s) • (B.label j u.1.val • u.2)
  rw [crossLabels B i j s hi hj u.1,mul_smul]

variable {E Y : ComplexManifold.{u}} [Group E.carrier] [MulAction G.carrier Y.carrier]
variable (q : EffectiveQuotient G E Y)

def principalChart (i s : S.carrier) (hi : s ∈ B.domain i) :
    Quotient (kernelOrbit B Y s) ≃ E.carrier :=
  let c : Quotient (kernelOrbit B Y s) → E.carrier :=
    Quotient.lift (fun p : PrincipalFiber B s => q.hom (B.label i p.val))
      (by
        rintro p w ⟨g,hp,hg⟩
        have hk : q.hom g = 1 := (q.kernel g).mpr hg
        change q.hom (B.label i p.val) = q.hom (B.label i w.val)
        rw [← hp,labelMul B i s hi p g,map_mul,hk,mul_one])
  Equiv.ofBijective c (by
    constructor
    · intro x z
      refine Quotient.inductionOn₂ x z ?_
      intro p w he
      change q.hom (B.label i p.val) = q.hom (B.label i w.val) at he
      apply Quotient.sound
      refine ⟨(B.label i p.val)⁻¹ * B.label i w.val,
        frameDifference B i s hi p w,?_⟩
      apply (q.kernel _).mp
      rw [map_mul,map_inv,he,inv_mul_cancel]
    · intro a
      obtain ⟨g,hg⟩ := q.onto a
      refine ⟨Quotient.mk (kernelOrbit B Y s) (actAt B (origin B i s hi) g),?_⟩
      change q.hom (B.label i (B.right (B.lift i s) g)) = a
      rw [B.label_right i s hi,hg])

def projected (i j s : S.carrier) : E.carrier := q.hom (baseChange B i j s)

theorem projectedHol (i j s : S.carrier) (hi : s ∈ B.domain i) (hj : s ∈ B.domain j) :
    Regular S E s (projected B q i j s) (projected B q i j) :=
  regularThrough (M := S) (N := G) (T := E) (x := s)
    (f := baseChange B i j) (k := fun t => q.hom t)
    (baseHol B i j s hi hj) (q.hol _ _ (here E _))

theorem projectedSelf (i s : S.carrier) (hi : s ∈ B.domain i) :
    projected B q i i s = 1 := by
  unfold projected
  rw [baseSelf B i s hi,map_one]

theorem projectedChain (i j k s : S.carrier) (hi : s ∈ B.domain i)
    (hj : s ∈ B.domain j) (hk : s ∈ B.domain k) :
    projected B q i k s = projected B q i j s * projected B q j k s := by
  unfold projected
  rw [baseChain B i j k s hi hj hk,map_mul]

theorem principalChange (i j s : S.carrier) (hi : s ∈ B.domain i)
    (hj : s ∈ B.domain j) (p : Quotient (kernelOrbit B Y s)) :
    principalChart B q i s hi p = projected B q i j s * principalChart B q j s hj p := by
  refine Quotient.inductionOn p ?_
  intro w
  change q.hom (B.label i w.val) =
    q.hom (B.label i (B.lift j s)) * q.hom (B.label j w.val)
  rw [crossLabels B i j s hi hj w,map_mul]

def rightAction (s : S.carrier) (p : Quotient (kernelOrbit B Y s))
    (a : E.carrier) : Quotient (kernelOrbit B Y s) :=
  (principalChart B q s s (B.cover s)).symm
    (principalChart B q s s (B.cover s) p * a)

theorem rightAction_inChart (i s : S.carrier) (hi : s ∈ B.domain i)
    (p : Quotient (kernelOrbit B Y s)) (a : E.carrier) :
    principalChart B q i s hi (rightAction B q s p a) =
      principalChart B q i s hi p * a := by
  rw [principalChange B q i s s hi (B.cover s) (rightAction B q s p a),
    principalChange B q i s s hi (B.cover s) p]
  unfold rightAction
  rw [Equiv.apply_symm_apply,mul_assoc]

theorem rightAction_mk (s : S.carrier) (p : PrincipalFiber B s) (g : G.carrier) :
    rightAction B q s (Quotient.mk (kernelOrbit B Y s) p) (q.hom g) =
      Quotient.mk (kernelOrbit B Y s) (actAt B p g) := by
  apply (principalChart B q s s (B.cover s)).injective
  rw [rightAction_inChart]
  change q.hom (B.label s p.val) * q.hom g = q.hom (B.label s (B.right p.val g))
  rw [labelMul B s s (B.cover s) p g,map_mul]

theorem rightAction_one (s : S.carrier) (p : Quotient (kernelOrbit B Y s)) :
    rightAction B q s p 1 = p := by
  apply (principalChart B q s s (B.cover s)).injective
  rw [rightAction_inChart,mul_one]

theorem rightAction_mul (s : S.carrier) (p : Quotient (kernelOrbit B Y s))
    (a b : E.carrier) :
    rightAction B q s (rightAction B q s p a) b = rightAction B q s p (a*b) := by
  apply (principalChart B q s s (B.cover s)).injective
  rw [rightAction_inChart,rightAction_inChart,rightAction_inChart,mul_assoc]

abbrev FrameIndex (s : S.carrier) := {i : S.carrier // s ∈ B.domain i}

def transitionD (i j s : S.carrier) : S.model →L[ℂ] E.model :=
  jac S E s (projected B q i j s) (projected B q i j)

def tangentFamily {I : Type*} {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    (d : I → I → (V × W) →ₗ[ℂ] W) : Submodule ℂ (V × (I → W)) where
  carrier := {u | ∀ i j, u.2 i = d i j (u.1,u.2 j)}
  zero_mem' := by
    intro i j
    exact (map_zero (d i j)).symm
  add_mem' := by
    intro u w hu hw i j
    exact (congrArg₂ (· + ·) (hu i j) (hw i j)).trans
      (map_add (d i j) (u.1,u.2 j) (w.1,w.2 j)).symm
  smul_mem' := by
    intro c u hu i j
    exact (congrArg (fun z : W => c • z) (hu i j)).trans
      (map_smul (d i j) c (u.1,u.2 j)).symm

def bundleTangent (H Z : ComplexManifold.{u})
    (tr : S.carrier → S.carrier → S.carrier → H.carrier)
    (A : H.carrier → Z.carrier → Z.carrier) (s : S.carrier)
    (C : FrameIndex B s → Z.carrier) :
    Submodule ℂ (S.model × (FrameIndex B s → Z.model)) :=
  tangentFamily (fun i j : FrameIndex B s =>
    (verticalD S H Z A (tr i.val j.val) s (C j) (C i)).toLinearMap)

/-- Differentiating the identity and composition laws on the actual
    product overlaps identifies compatible vectors with one product
    tangent space, for any frame containing the point. -/
theorem bundleTangent_chart (H Z : ComplexManifold.{u}) [Group H.carrier]
    (tr : S.carrier → S.carrier → S.carrier → H.carrier)
    (reg : ∀ i j s, s ∈ B.domain i → s ∈ B.domain j →
      Regular S H s (tr i j s) (tr i j))
    (diag : ∀ i s, s ∈ B.domain i → tr i i s = 1)
    (chain : ∀ i j k s, s ∈ B.domain i → s ∈ B.domain j → s ∈ B.domain k →
      tr i k s = tr i j s * tr j k s)
    (A : H.carrier → Z.carrier → Z.carrier) (ha : HolTwo H Z Z A)
    (unitA : ∀ z, A 1 z = z) (mulA : ∀ g k z, A (g*k) z = A g (A k z))
    (s : S.carrier) (C : FrameIndex B s → Z.carrier)
    (hc : ∀ i j : FrameIndex B s, C i = A (tr i.val j.val s) (C j))
    (k : FrameIndex B s) :
    Function.Bijective (fun u : ↥(bundleTangent B H Z tr A s C) => (u.val.1,u.val.2 k)) := by
  let g (i j : FrameIndex B s) := tr i.val j.val
  let p (i : FrameIndex B s) := (center S s,center Z (C i))
  let F (i j : FrameIndex B s) := overlapMap S H Z A (g i j) s (C j) (C i)
  let L (i j : FrameIndex B s) := overlapD S H Z A (g i j) s (C j) (C i)
  let d (i j : FrameIndex B s) :=
    (verticalD S H Z A (g i j) s (C j) (C i)).toLinearMap
  have calcAt (i j : FrameIndex B s) :=
    overlapCalculus (S := S) (E := H) (Z := Z) (A := A) (g := g i j)
      (s := s) (z := C j) (w := C i) ha
      (reg i.val j.val s i.property j.property)
      (by
        change A (tr i.val j.val s) (C j) ∈ (frame Z (C i)).source
        rw [← hc i j]
        exact here Z _)
  have dF (i j : FrameIndex B s) : HasFDerivAt (F i j) (L i j) (p j) :=
    (calcAt i j).2.2
  have readD (i j : FrameIndex B s) (v : S.model) (w : Z.model) :
      d i j (v,w) = (L i j (v,w)).2 := by
    change (fderiv ℂ (F i j) (p j) (v,w)).2 = _
    rw [(dF i j).fderiv]
  have atCenter (i j : FrameIndex B s) : F i j (p j) = p i := by
    change (center S s,frame Z (C i)
      (A (tr i.val j.val (back S s (center S s)))
        (back Z (C j) (center Z (C j))))) = (center S s,center Z (C i))
    rw [back_center,back_center,← hc i j] <;> rfl
  have inDomain (i j : FrameIndex B s) :
      ∀ᶠ u in 𝓝 (p j), back S s u.1 ∈ B.domain i.val := by
    have hb : ContinuousAt (back S s) (center S s) :=
      (frame S s).symm.continuousAt ((frame S s).map_source (here S s))
    have hp : ContinuousAt (fun u : S.model × Z.model => u.1) (p j) := by fun_prop
    have hn : ∀ᶠ t in 𝓝 (back S s (center S s)), t ∈ B.domain i.val := by
      rw [back_center]
      exact (B.domain_open i.val).mem_nhds i.property
    exact hp.eventually (hb.eventually hn)
  have same (i : FrameIndex B s) : F i i =ᶠ[𝓝 (p i)] id := by
    have hp : ContinuousAt (fun u : S.model × Z.model => u.2) (p i) := by fun_prop
    have ht : ∀ᶠ t in 𝓝 (center Z (C i)), t ∈ (frame Z (C i)).target :=
      (frame Z (C i)).open_target.mem_nhds ((frame Z (C i)).map_source (here Z (C i)))
    filter_upwards [inDomain i i,hp.eventually ht] with u hu hv
    apply Prod.ext
    · rfl
    · change frame Z (C i)
        (A (tr i.val i.val (back S s u.1)) (back Z (C i) u.2)) = u.2
      rw [diag i.val _ hu,unitA]
      exact (frame Z (C i)).right_inv hv
  have compose (i j l : FrameIndex B s) : F i j ∘ F j l =ᶠ[𝓝 (p l)] F i l := by
    filter_upwards [inDomain i l,inDomain j l,inDomain l l,(calcAt j l).1]
      with u hi hj hl hsrc
    have hb : back Z (C j) (frame Z (C j)
        (A (g j l (back S s u.1)) (back Z (C l) u.2))) =
        A (g j l (back S s u.1)) (back Z (C l) u.2) :=
      (frame Z (C j)).left_inv hsrc
    have ht : g i l (back S s u.1) =
        g i j (back S s u.1) * g j l (back S s u.1) :=
      chain i.val j.val l.val _ hi hj hl
    apply Prod.ext
    · rfl
    · change frame Z (C i)
        (A (g i j (back S s u.1))
          (back Z (C j) (frame Z (C j)
            (A (g j l (back S s u.1)) (back Z (C l) u.2))))) =
        frame Z (C i) (A (g i l (back S s u.1)) (back Z (C l) u.2))
      rw [hb,ht,mulA]
  have idD (i : FrameIndex B s) (v : S.model) (w : Z.model) : d i i (v,w) = w := by
    have h : L i i = ContinuousLinearMap.id ℂ (S.model × Z.model) := by
      rw [← (dF i i).fderiv,(same i).fderiv_eq,fderiv_id]
    exact (readD i i v w).trans (congrArg Prod.snd (DFunLike.congr_fun h (v,w)))
  have mulD (i j l : FrameIndex B s) (v : S.model) (w : Z.model) :
      d i j (v,d j l (v,w)) = d i l (v,w) := by
    have hij : HasFDerivAt (F i j) (L i j) (F j l (p l)) := by
      rw [atCenter j l]
      exact dF i j
    have h : (L i j).comp (L j l) = L i l := by
      rw [← (hij.comp (p l) (dF j l)).fderiv,
        (compose i j l).fderiv_eq,(dF i l).fderiv]
    rw [readD i j,readD j l,readD i l]
    exact congrArg Prod.snd (DFunLike.congr_fun h (v,w))
  constructor
  · intro u w huw
    have hbase := congrArg (fun p : S.model × Z.model => p.1) huw
    apply Subtype.ext
    apply Prod.ext
    · exact hbase
    · funext i
      exact (u.property i k).trans ((congrArg (d i k) huw).trans (w.property i k).symm)
  · rintro ⟨v,w⟩
    have hz : (v,fun i : FrameIndex B s => d i k (v,w)) ∈ bundleTangent B H Z tr A s C := by
      intro i j
      exact (mulD i j k v w).symm
    refine ⟨⟨_,hz⟩,?_⟩
    apply Prod.ext
    · rfl
    · exact idD k v w

def associatedTangent (Y : ComplexManifold.{u}) [MulAction G.carrier Y.carrier]
    (s : S.carrier) (x : Quotient (pairOrbit B Y s)) :
    Submodule ℂ (S.model × (FrameIndex B s → Y.model)) :=
  bundleTangent B G Y (baseChange B) (fun g y => g • y) s
    (fun i => associatedChart B Y i.val s i.property x)

def principalTangent (s : S.carrier) (p : Quotient (kernelOrbit B Y s)) :
    Submodule ℂ (S.model × (FrameIndex B s → E.model)) :=
  bundleTangent B E E (projected B q) (fun g k => g*k) s
    (fun i => principalChart B q i.val s i.property p)

theorem associatedTangent_chart (ha : HolAction G Y)
    (s : S.carrier) (x : Quotient (pairOrbit B Y s)) (k : FrameIndex B s) :
    Function.Bijective (fun u : ↥(associatedTangent B Y s x) => (u.val.1,u.val.2 k)) :=
  bundleTangent_chart B G Y (baseChange B) (baseHol B) (baseSelf B) (baseChain B)
    (fun g y => g • y) ha (one_smul G.carrier) (fun g h y => mul_smul g h y) s
    (fun i => associatedChart B Y i.val s i.property x)
    (fun i j => associatedChange B Y i.val j.val s i.property j.property x) k

theorem principalTangent_chart (hm : HolTwo E E E (fun g k => g*k))
    (s : S.carrier) (p : Quotient (kernelOrbit B Y s)) (k : FrameIndex B s) :
    Function.Bijective (fun u : ↥(principalTangent B q s p) => (u.val.1,u.val.2 k)) :=
  bundleTangent_chart B E E (projected B q) (projectedHol B q)
    (projectedSelf B q) (projectedChain B q)
    (fun g h => g*h) hm (fun g => one_mul g) (fun g h z => mul_assoc g h z) s
    (fun i => principalChart B q i.val s i.property p)
    (fun i j => principalChange B q i.val j.val s i.property j.property p) k

end ComplexFiberBundle.Geometry.AssociatedBundles.EffectiveLifts
end