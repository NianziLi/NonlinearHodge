import NonlinearBKNMorphism.Geometry.HiggsBundles.PrincipalConnectionForms
import NonlinearBKNMorphism.Geometry.ComplexBundles.UnderlyingRealManifold

noncomputable section
open Set Filter
open scoped Topology ContDiff Manifold
open NonlinearHodge.PaperGeometry
open NzLean.RelativelyKahlerFibrations.Lemma426

namespace ComplexFiberBundle.Geometry.KahlerFibrations.Reduction

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

variable {S H P : ComplexManifold.{0}} [Group H.carrier]
  {J K D R : Type}
  [NormedAddCommGroup K] [NormedSpace ℝ K]
  [Group J] [TopologicalSpace J] [ChartedSpace K J]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [TopologicalSpace R] [ChartedSpace D R]
  {π : PrincipalAtlas ℂ S.model H.model P.model S.carrier H.carrier P.carrier}

/-- Smooth reduction, independent of the global complexification property
and of the infinitesimal splitting of the Lie algebra. -/
structure WeakReduction
    (π : PrincipalAtlas ℂ S.model H.model P.model S.carrier H.carrier P.carrier)
    (J K D R : Type) [NormedAddCommGroup K] [NormedSpace ℝ K]
    [Group J] [TopologicalSpace J] [ChartedSpace K J]
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    [TopologicalSpace R] [ChartedSpace D R] where
  hom : J →* H.carrier
  homSmooth : ContMDiff 𝓘(ℝ,K) 𝓘(ℝ,H.model) ∞ (fun k => hom k)
  bundle : PrincipalAtlas ℝ S.model K D S.carrier J R
  inc : R → P.carrier
  smooth : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,P.model) ∞ inc
  immersion : ∀ r : R, Function.Injective (tangentD ℝ D P.model inc r)
  over : ∀ r : R, π.proj (inc r) = bundle.proj r
  intertwines : ∀ (r : R) (k : J), inc (bundle.act (r,k)) = π.act (inc r,hom k)

variable (i : WeakReduction π J K D R)

def WeakReduction.dhom : K →L[ℝ] H.model :=
  tangentD ℝ K H.model (fun k => i.hom k) 1

def WeakReduction.di (r : R) : D →L[ℝ] P.model :=
  tangentD ℝ D P.model i.inc r

def WeakReduction.orbit (r : R) : K →L[ℝ] D :=
  tangentD ℝ K D (fun k => i.bundle.act (r,k)) 1

def fullOrbit (π : PrincipalAtlas ℂ S.model H.model P.model S.carrier H.carrier P.carrier) (p : P.carrier) : H.model →L[ℂ] P.model :=
  tangentD ℂ H.model P.model (fun g => π.act (p,g)) 1

def WeakReduction.split : Prop :=
  Function.Bijective (fun z : K × K => i.dhom z.1 + Complex.I • i.dhom z.2)

def WeakReduction.tangentSplit (r : R) : Prop :=
  Function.Bijective (fun z : D × K => i.di r z.1 + Complex.I • i.di r (i.orbit r z.2))

def WeakReduction.inBoth (r : R) (w : P.model) : Prop :=
  (∃ v : D, i.di r v = w) ∧ ∃ v : D, i.di r v = Complex.I • w

def SmoothAlong (A : P.carrier → P.model →L[ℂ] H.model) : Prop :=
  ∀ (W Z : Type) [NormedAddCommGroup W] [NormedSpace ℝ W]
    [TopologicalSpace Z] [ChartedSpace W Z] [IsManifold 𝓘(ℝ,W) ∞ Z]
    (a : Z) (r : Z → R) (v : Z → P.model),
    ContMDiffAt 𝓘(ℝ,W) 𝓘(ℝ,D) ∞ r a →
    TangentPlot P.model W a (i.inc ∘ r) v →
    ContMDiffAt 𝓘(ℝ,W) 𝓘(ℝ,H.model) ∞ (fun z => A (i.inc (r z)) (v z)) a

end ComplexFiberBundle.Geometry.KahlerFibrations.Reduction
end

noncomputable section
open Set Filter
open scoped Topology ContDiff Manifold
open NonlinearHodge.PaperGeometry
open NzLean.RelativelyKahlerFibrations.Lemma426
namespace ComplexFiberBundle.Geometry.KahlerFibrations.Reduction
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2700000

namespace Axes
variable {𝕜 B G U S H P : Type} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup B] [NormedSpace 𝕜 B]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    [NormedAddCommGroup U] [NormedSpace 𝕜 U]
    [TopologicalSpace S] [ChartedSpace B S]
    [Group H] [TopologicalSpace H] [ChartedSpace G H]
    [TopologicalSpace P] [ChartedSpace U P]
    (π : PrincipalAtlas 𝕜 B G U S H P)

def base (p : P) := tangentD 𝕜 U B π.proj p
def orbit (p : P) := tangentD 𝕜 G U (fun g => π.act (p,g)) 1
def right (g : H) (p : P) := tangentD 𝕜 U U (fun p => π.act (p,g)) p
def ad (𝕜 : Type) [NontriviallyNormedField 𝕜] (G : Type) [NormedAddCommGroup G] [NormedSpace 𝕜 G] [ChartedSpace G H] (g : H) :=
  tangentD 𝕜 G G (fun h => g⁻¹ * h * g) 1


theorem chain {Z M : Type} [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]
    [TopologicalSpace M] [ChartedSpace Z M]
    {f : S → P} {g : P → M} {x : S}
    (hg : MDifferentiableAt 𝓘(𝕜,U) 𝓘(𝕜,Z) g (f x))
    (hf : MDifferentiableAt 𝓘(𝕜,B) 𝓘(𝕜,U) f x) (b : B) :
    tangentD 𝕜 U Z g (f x) (tangentD 𝕜 B U f x b) =
      tangentD 𝕜 B Z (g ∘ f) x b :=
  congrArg (fun L : B →L[𝕜] Z => L b) (mfderiv_comp x hg hf).symm

theorem germ {f g : S → P} {x : S} (he : f =ᶠ[𝓝 x] g) :
    tangentD 𝕜 B U f x = tangentD 𝕜 B U g x := by
  have ht := he.mfderiv_eq (I := 𝓘(𝕜,B)) (I' := 𝓘(𝕜,U))
  exact ht

theorem dId (p : P) (u : U) : tangentD 𝕜 U U (@id P) p u = u := by
  unfold tangentD
  rw [mfderiv_id]
  rfl

theorem orbitDiff (p : P) (g : H) :
    MDifferentiableAt 𝓘(𝕜,G) 𝓘(𝕜,U) (fun k => π.act (p,k)) g :=
  ((π.regularAct (p,g)).mdifferentiableAt (by simp)).comp g
    (mdifferentiableAt_const.prodMk mdifferentiableAt_id)

theorem rightDiff (g : H) (p : P) :
    MDifferentiableAt 𝓘(𝕜,U) 𝓘(𝕜,U) (fun q => π.act (q,g)) p :=
  ((π.regularAct (p,g)).mdifferentiableAt (by simp)).comp p
    (mdifferentiableAt_id.prodMk mdifferentiableAt_const)

theorem base_right (g : H) (p : P) (u : U) :
    base π (π.act (p,g)) (right π g p u) = base π p u := by
  have he : π.proj ∘ (fun q => π.act (q,g)) = π.proj := funext fun q => π.over q g
  have hd := chain ((π.regularProj _).mdifferentiableAt (by simp)) (rightDiff π g p) u
  rw [he] at hd
  exact hd

theorem base_orbit (p : P) (ξ : G) : base π p (orbit π p ξ) = 0 := by
  have he : π.proj ∘ (fun k => π.act (p,k)) = (fun _ => π.proj p) := funext (π.over p)
  have hd := chain ((π.regularProj _).mdifferentiableAt (by simp)) (orbitDiff π p 1) ξ
  rw [π.rightOne,he] at hd
  unfold tangentD at hd
  rw [mfderiv_const] at hd
  exact hd

theorem right_mul (g h : H) (p : P) (u : U) :
    right π h (π.act (p,g)) (right π g p u) = right π (g*h) p u := by
  have hd := chain (rightDiff π h _) (rightDiff π g p) u
  rw [show (fun t => π.act (t,h)) ∘ (fun q => π.act (q,g)) = (fun q => π.act (q,g*h)) from
    funext fun q => π.rightMul q g h] at hd
  exact hd

theorem right_one (p : P) (u : U) : right π 1 p u = u := by
  unfold right
  rw [show (fun q => π.act (q,1)) = id from funext π.rightOne]
  exact dId p u

variable [LieGroup 𝓘(𝕜,G) ∞ H]

theorem right_orbit (g : H) (p : P) (ξ : G) :
    right π g p (orbit π p ξ) = orbit π (π.act (p,g)) (ad 𝕜 G g ξ) := by
  let q := π.act (p,g)
  let c := fun h : H => g⁻¹ * h * g
  have hc : ContMDiffAt 𝓘(𝕜,G) 𝓘(𝕜,G) ∞ c 1 :=
    (contMDiffAt_const.mul contMDiffAt_id).mul contMDiffAt_const
  have h1 := chain (rightDiff π g _) (orbitDiff π p 1) ξ
  have h2 := chain (orbitDiff π q _) (hc.mdifferentiableAt (by simp)) ξ
  have he : (fun t => π.act (t,g)) ∘ (fun k => π.act (p,k)) =
      (fun k => π.act (q,k)) ∘ c := by
    funext k
    unfold q c
    simp only [Function.comp_apply,π.rightMul,← mul_assoc,mul_inv_cancel,one_mul]
  rw [π.rightOne,he] at h1
  rw [show c 1 = 1 by simp [c]] at h2
  exact h1.trans h2.symm

/-- A regular product frame centred at any prescribed bundle element. -/
theorem frame (p : P) :
    ∃ (s : S → P) (t : P → H),
      s (π.proj p) = p ∧ t p = 1 ∧
      MDifferentiableAt 𝓘(𝕜,B) 𝓘(𝕜,U) s (π.proj p) ∧
      MDifferentiableAt 𝓘(𝕜,U) 𝓘(𝕜,G) t p ∧
      (π.proj ∘ s =ᶠ[𝓝 (π.proj p)] id) ∧
      (∀ g, t (π.act (p,g)) = g) ∧
      (fun q => π.act (s (π.proj q), t q)) =ᶠ[𝓝 p] id := by
  obtain ⟨O,σ,τ,hO,hp,hσ,hτ⟩ := π.frames (π.proj p)
  let s := fun x => π.act (σ x,τ p)
  let t := fun q => (τ p)⁻¹ * τ q
  have sp : s (π.proj p) = p := (hτ p hp).1
  have ht : ContMDiffAt 𝓘(𝕜,U) 𝓘(𝕜,G) ∞ t p :=
    contMDiffAt_const.mul (hτ p hp).2
  refine ⟨s,t,sp,inv_mul_cancel _,(rightDiff π (τ p) _).comp _
    ((hσ _ hp).2.1.mdifferentiableAt (by simp)),ht.mdifferentiableAt (by simp),?_,?_,?_⟩
  · filter_upwards [hO.mem_nhds hp] with x hx
    exact (π.over (σ x) (τ p)).trans (hσ x hx).1
  · intro g
    have hg : π.act (p,g) = π.act (σ (π.proj p),τ p * g) :=
      (congrArg (fun q => π.act (q,g)) sp.symm).trans (π.rightMul _ _ _)
    rw [hg]
    unfold t
    rw [(hσ _ hp).2.2,inv_mul_cancel_left]
  · filter_upwards [(π.regularProj.continuous.tendsto p).eventually (hO.eventually_mem hp)]
      with q hq
    unfold s t
    rw [π.rightMul,mul_inv_cancel_left]
    exact (hτ q hq).1

theorem base_onto (p : P) : Function.Surjective (base π p) := by
  obtain ⟨s,t,hs,_,hds,_,hsec,_⟩ := frame π p
  intro b
  refine ⟨tangentD 𝕜 B U s (π.proj p) b,?_⟩
  have hd := chain ((π.regularProj _).mdifferentiableAt (by simp)) hds b
  rw [hs,germ hsec,dId] at hd
  exact hd

theorem orbit_injective (p : P) : Function.Injective (orbit π p) := by
  obtain ⟨s,t,_,_,_,hdt,_,ht,_⟩ := frame π p
  have hk (ξ : G) : tangentD 𝕜 U G t p (orbit π p ξ) = ξ := by
    have h : MDifferentiableAt 𝓘(𝕜,U) 𝓘(𝕜,G) t (π.act (p,1)) := by rwa [π.rightOne]
    have hd := chain (f := fun g => π.act (p,g)) h (orbitDiff π p 1) ξ
    rw [π.rightOne,show t ∘ (fun g => π.act (p,g)) = id from funext ht,dId] at hd
    exact hd
  exact Function.LeftInverse.injective (show Function.LeftInverse
    (tangentD 𝕜 U G t p) (orbit π p) from hk)

/-- The kernel of the principal projection is exactly the fundamental
vectors, from differentiating the local product identity. -/
theorem vertical (p : P) (u : U) (hu : base π p u = 0) :
    ∃ ξ : G, orbit π p ξ = u := by
  obtain ⟨s,t,hs,ht,hds,hdt,_,_,he⟩ := frame π p
  let q := s ∘ π.proj
  have hp := (π.regularProj p).mdifferentiableAt (by simp)
  have hq := hds.comp p hp
  have h0 : tangentD 𝕜 U U q p u = 0 := by
    rw [show tangentD 𝕜 U U q p u = _ from (chain hds hp u).symm]
    change tangentD 𝕜 B U s _ (base π p u) = 0
    rw [hu,map_zero]
  let ξ := tangentD 𝕜 U G t p u
  refine ⟨ξ,?_⟩
  have h₁ : tangentD 𝕜 U U (fun z => π.act (q z,t z)) p u =
      productD 𝕜 U G U π.act p 1 (0,ξ) := by
    have hh : tangentD 𝕜 U U (fun z => π.act (q z,t z)) p u =
        productD 𝕜 U G U π.act (q p) (t p) (tangentD 𝕜 U U q p u,ξ) := by
      have h := mfderiv_comp p ((π.regularAct (q p,t p)).mdifferentiableAt (by simp))
        (hq.prodMk hdt)
      rw [mfderiv_prodMk hq hdt] at h
      exact congrArg (fun T : U →L[𝕜] U => T u) h
    rw [hh,h0,show q p = p from hs,ht]
  have h₂ : orbit π p ξ = productD 𝕜 U G U π.act p 1 (0,ξ) := by
    have hp' : MDifferentiableAt 𝓘(𝕜,G) 𝓘(𝕜,U) (fun _ : H => p) 1 := mdifferentiableAt_const
    have hi : MDifferentiableAt 𝓘(𝕜,G) 𝓘(𝕜,G) (@id H) 1 := mdifferentiableAt_id
    have h := (((π.regularAct (p,1)).mdifferentiableAt (by simp)).hasMFDerivAt.comp 1
      (hp'.hasMFDerivAt.prodMk hi.hasMFDerivAt)).mfderiv
    simp only [mfderiv_id,mfderiv_const] at h
    exact congrArg (fun T : G →L[𝕜] U => T ξ) h
  have eq : (fun z => π.act (q z,t z)) =ᶠ[𝓝 p] id := he
  rw [h₂,← h₁,germ eq,dId]

/-- The algebraic connection data prior to checking smoothness. -/
structure Algebraic (π : PrincipalAtlas 𝕜 B G U S H P) where
  l : P → B →L[𝕜] U
  a : P → U →L[𝕜] G
  splits : ∀ p b, base π p (l p b) = b
  invariant : ∀ g p b, right π g p (l p b) = l (π.act (p,g)) b
  formula : ∀ p u, orbit π p (a p u) = u - l p (base π p u)

variable {π}

theorem make [CompleteSpace 𝕜] [FiniteDimensional 𝕜 U]
    (l : P → B →L[𝕜] U) (hs : ∀ p b, base π p (l p b) = b)
    (hi : ∀ g p b, right π g p (l p b) = l (π.act (p,g)) b) :
    ∃ A : Algebraic π, A.l = l := by
  have h (p : P) (u : U) : ∃ ξ, orbit π p ξ = u - l p (base π p u) :=
    vertical π p _ (by rw [map_sub,hs,sub_self])
  choose a ha using h
  let t (p : P) : U →ₗ[𝕜] G :=
    { toFun := a p
      map_add' := by
        intro u v
        apply orbit_injective π p
        rw [map_add,ha,ha,ha,map_add,map_add]
        abel
      map_smul' := by
        intro c u
        apply orbit_injective π p
        simp only [RingHom.id_apply,map_smul,ha,smul_sub] }
  exact ⟨⟨l,fun p => (t p).toContinuousLinearMap,hs,hi,ha⟩,rfl⟩

namespace Algebraic
variable (A : Algebraic π)

theorem kills (p : P) (b : B) : A.a p (A.l p b) = 0 := by
  apply orbit_injective π p
  rw [A.formula,A.splits,sub_self,map_zero]

theorem reproduces (p : P) (ξ : G) : A.a p (orbit π p ξ) = ξ := by
  apply orbit_injective π p
  rw [A.formula,base_orbit,map_zero,sub_zero]

omit [LieGroup 𝓘(𝕜,G) ∞ H] in
theorem decompose (p : P) (u : U) :
    A.l p (base π p u) + orbit π p (A.a p u) = u := by
  rw [A.formula,add_sub_cancel]

theorem equivariant (g : H) (p : P) (u : U) :
    A.a (π.act (p,g)) (right π g p u) = ad 𝕜 G g (A.a p u) := by
  apply orbit_injective π _
  rw [← right_orbit,A.formula,A.formula,base_right,map_sub,A.invariant]

def toConnection [NormedSpace ℝ U] [NormedSpace ℝ B] [NormedSpace ℝ G]
    (hh : SmoothLift U B π.proj (fun p b => A.l p b))
    (ha : SmoothOne U G (fun p u => A.a p u)) :
    PrincipalConnection π :=
  ⟨A.l,A.a,hh,ha,A.splits,A.kills,A.reproduces,A.decompose,A.invariant,A.equivariant⟩

end Algebraic

end Axes

end ComplexFiberBundle.Geometry.KahlerFibrations.Reduction
end
