import NonlinearBKNMorphism.Geometry.KahlerFibrations.KillingFieldTransport
import NonlinearBKNMorphism.Geometry.KahlerFibrations.StabilizerMomentPrimitive
import NonlinearBKNMorphism.Geometry.KahlerFibrations.HamiltonianHolomorphicFlowLift

noncomputable section
open Filter Set MeasureTheory
open scoped ContDiff Topology Manifold
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open NzLean.NonlinearHarmonicMetrics.KahlerVolumeLieDerivative
open ComplexFiberBundle.Geometry.Mabuchi
open ComplexFiberBundle.Geometry.Mabuchi.IntegralTransport
open NzLean.HolomorphicConnections.FiniteEvaluationsForVerticalFields
open ComplexFiberBundle.Geometry.HolomorphicConnections.FiniteTangent
open ComplexFiberBundle.Geometry.KahlerFibrations.ComponentPrimitives
open ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle

namespace ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedKilling

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
  [MeasurableSpace Y] {ι : Type*} {H : LineAtlas n Y ι} {om : Forms n Y}

local notation "E" => Coord n

/-- The vector field is the infinitesimal generator of the smooth
holomorphic flow, measured in every chart on its domain. -/
def Generates (Z : holFields E Y) (F : HolFlow n Y) : Prop :=
  ∀ c x, x ∈ c.dom → F.W c x = patchField Z c x

/-- The infinitesimal action of the polarized stabilizer, realized as
generators of its actual smooth one-parameter subgroups on the base. -/
def Infinitesimal [BorelSpace Y] (H : LineAtlas n Y ι) (om : Forms n Y)
    (Z : holFields E Y) : Prop :=
  ∃ F : HolFlow n Y, Generates Z F ∧ ∀ t, Stabilizes H om (F.φ t)

def contraction (om : Forms n Y) : holFields E Y →ₗ[ℝ] Covectors n Y where
  toFun Z c z := om c z.val (patchField Z c z.val)
  map_add' Z W := by
    funext c z
    rw [patch_add,map_add]
    rfl
  map_smul' r Z := by
    funext c z
    rw [patch_smul,map_smul]
    rfl

/-- Exactness as an explicit smooth primitive, with no period or
normalization assumptions. -/
def Hamiltonian (om : Forms n Y) (Z : holFields E Y) : Prop :=
  ∃ h : Y → ℝ, SmoothPotential (n := n) h ∧ ∀ c : Patch n Y, ∀ x ∈ c.dom,
    fderiv ℝ (h ∘ c.param) x = om c x (patchField Z c x)

/-- The linear subspace obtained by taking the preimage of the range
of d under the actual contraction map. -/
def hamiltonians (om : Forms n Y) : Submodule ℝ (holFields E Y) :=
  (LinearMap.range realDifferential).comap (contraction om)

lemma mem_hamiltonians (Z : holFields E Y) :
    Z ∈ hamiltonians om ↔ Hamiltonian om Z := by
  constructor
  · rintro ⟨h,hh⟩
    exact ⟨h.val,h.property,fun c x hx => congrFun (congrFun hh c) ⟨x,hx⟩⟩
  · rintro ⟨h,hh,hd⟩
    exact ⟨⟨h,hh⟩,funext fun c => funext fun x => hd c x.val x.property⟩

variable [IsManifold 𝓘(ℂ,Coord n) ∞ Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]

theorem infinitesimal_iff (ho : Kahler om) (hH : InChernClass H om)
    (Z : holFields E Y) : Infinitesimal H om Z ↔ Hamiltonian om Z := by
  constructor
  · rintro ⟨F,hF,hk⟩
    obtain ⟨h,hh,hd⟩ := stabilizer_primitive ho hH hk
    refine ⟨h,hh,fun c x hx => ?_⟩
    rw [hd c x hx,hF c x hx]
  · rintro ⟨h,hh,hd⟩
    obtain ⟨F,hF,_,_,_,_,_,hl⟩ := hamiltonianHolomorphicFlowLift ho hH Z h hh.2
      (fun c x hx v => DFunLike.congr_fun (hd c x hx) v)
    exact ⟨F,by rw [Generates,hF]; exact fun _ _ _ => rfl,hl.stabilizes⟩

/-- This also gives the characterization for any given parametrization
of the field by a complete real holomorphic flow. -/
theorem flow_iff (ho : Kahler om) (hH : InChernClass H om)
    (Z : holFields E Y) {F : HolFlow n Y} (hF : Generates Z F) :
    (∀ t, Stabilizes H om (F.φ t)) ↔ Hamiltonian om Z := by
  refine ⟨fun hs => (infinitesimal_iff ho hH Z).mp ⟨F,hF,hs⟩,?_⟩
  rintro ⟨h,hh,hd⟩
  obtain ⟨f,hf,he⟩ := chern_metric ho hH
  obtain ⟨L,hL⟩ := lift_of_hamiltonian F ho hf he h hh.2 (by
    intro c x hx v
    rw [hd c x hx,hF c x hx])
  exact hL.stabilizes

omit [CompactSpace Y] [T2Space Y] in
theorem flow_field (F : HolFlow n Y) : ∃! Z : holFields E Y, Generates Z F := by
  obtain ⟨Z,hZ,hu⟩ := field_of_patches F.W (field_law F) F.hol
  exact ⟨Z,fun c x hx => (hZ c x hx).symm,fun W hw => hu W fun c x hx => (hw c x hx).symm⟩

private theorem pull_injective (k : Bihol n Y) : Function.Injective (pullField k) := by
  have key (Z : holFields E Y) (c : Patch n Y) (x : E) (hx : x ∈ c.dom) :
      patchField (pullField k Z) (move (reverseBihol k) c) x = patchField Z c x := by
    rw [pullField_patch k Z (move (reverseBihol k) c) x hx]
    obtain ⟨F,hF⟩ := compactHolomorphicFlow Z
    rw [← hF]
    have ht := field_law F (move k (move (reverseBihol k) c)) c x id hx hx
      differentiableAt_id (Eventually.of_forall (fun y => k.e.apply_symm_apply (c.param y)))
    simpa using ht
  intro Z W hw
  apply patch_ext
  intro c x hx
  rw [← key Z c x hx,← key W c x hx,hw]

/-- Contraction with the Kähler form, valued in exact forms on the
subspace of infinitesimal polarized isometries. -/
def exactContraction (om : Forms n Y) : hamiltonians om →ₗ[ℝ] ExactOneForm n Y :=
  ((contraction om).comp (hamiltonians om).subtype).codRestrict
    (LinearMap.range realDifferential) (fun Z => Z.property)

private theorem pull_contraction (k : Bihol n Y) (hk : pull k om = om)
    (Z : hamiltonians om) :
    contraction om (pullField k Z.val) = (pullExact k (exactContraction om Z)).val := by
  funext c z
  change om c z.val (patchField (pullField k Z.val) c z.val) =
    om (move k c) z.val (patchField Z.val (move k c) z.val)
  rw [pullField_patch k Z.val c _ z.property,show om (move k c) = om c from congrFun hk c]

def inverseAdjoint (k : Bihol n Y) (hk : pull k om = om) :
    hamiltonians om →ₗ[ℝ] hamiltonians om :=
  ((pullField k).comp (hamiltonians om).subtype).codRestrict (hamiltonians om)
    (fun Z => by
      change contraction om (pullField k Z.val) ∈ LinearMap.range realDifferential
      rw [pull_contraction k hk]
      exact (pullExact k (exactContraction om Z)).property)

lemma inverseAdjoint_bijective (k : Bihol n Y) (hk : pull k om = om) :
    Function.Bijective (inverseAdjoint k hk) := by
  have : FiniteDimensional ℝ (holFields E Y) := fields_finite
  have hi : Function.Injective (inverseAdjoint k hk) := by
    intro Z W h
    exact Subtype.ext (pull_injective k (congrArg Subtype.val h))
  exact ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩

lemma inverseAdjoint_pull (k : Bihol n Y) (hk : pull k om = om) (Z : hamiltonians om) :
    exactContraction om (inverseAdjoint k hk Z) = pullExact k (exactContraction om Z) :=
  Subtype.ext (pull_contraction k hk Z)

omit [IsManifold 𝓘(ℂ,Coord n) ∞ Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y] in
lemma patch_csmul (r : ℂ) (Z : holFields E Y) (c : Patch n Y) (x : E) :
    patchField (r • Z) c x = r • patchField Z c x := by
  unfold patchField
  exact map_smul (fderiv ℂ (reader c ∘ (chartAt E (c.param x)).symm)
    (origin E (c.param x))) r (Z.val (c.param x))

/-- A compatible field whose J-rotation has a potential is an imaginary
infinitesimal polarized isometry. The sign comes from J² = −1. -/
theorem imaginary_infinitesimal (ho : Kahler om) (hH : InChernClass H om)
    (V : Patch n Y → Coord n → Coord n) (hl : PoissonFieldLaw V)
    (hs : ∀ c, ContDiffOn ℂ ∞ (V c) c.dom) (p : Y → ℝ) (hp : SmoothPotential (n := n) p)
    (hd : ∀ c : Patch n Y, ∀ x ∈ c.dom, ∀ v,
      fderiv ℝ (p ∘ c.param) x v = om c x (Complex.I • V c x) v) :
    ∃ Z : holFields (Coord n) Y, Infinitesimal H om Z ∧
      ∀ c x, x ∈ c.dom → V c x = Complex.I • patchField Z c x := by
  obtain ⟨X,hX,_⟩ := field_of_patches V hl hs
  refine ⟨(-Complex.I) • X,(infinitesimal_iff ho hH _).mpr ?_,?_⟩
  · refine ⟨fun y => -p y,⟨hp.1.neg,fun c => (hp.2 c).neg⟩,?_⟩
    intro c x hx
    have h := ((hp.2 c).contDiffAt (c.openDom.mem_nhds hx)).differentiableAt (by simp)
    change fderiv ℝ (-(p ∘ c.param)) x = _
    rw [h.hasFDerivAt.neg.fderiv,patch_csmul,hX c x hx,neg_smul,map_neg]
    exact congrArg Neg.neg (ContinuousLinearMap.ext (hd c x hx))
  · intro c x hx
    rw [patch_csmul,hX c x hx,smul_smul,mul_neg,Complex.I_mul_I,neg_neg,one_smul]

/-- A compact Kähler manifold has no nonzero holomorphic field
whose real and imaginary parts are both Hamiltonian isometries. -/
theorem totally_real (ho : Kahler om) {Z : holFields (Coord n) Y}
    (hZ : Z ∈ hamiltonians om) (hI : Complex.I • Z ∈ hamiltonians om) : Z = 0 := by
  obtain ⟨f,hf,df⟩ := (mem_hamiltonians _).mp hZ
  obtain ⟨g,hg,dg⟩ := (mem_hamiltonians _).mp hI
  have hflat (c : Patch n Y) (x : E) (hx : x ∈ c.dom) (a b : E) :
      2 * ddc g c x a b = 0 := by
    have h₁ := (hf.2 c).contDiffAt (c.openDom.mem_nhds hx)
    have h₂ := (hg.2 c).contDiffAt (c.openDom.mem_nhds hx)
    have HD (u v : E) : fderiv ℝ (fderiv ℝ (g ∘ c.param)) x u (Complex.I • v) =
        fderiv ℝ (fderiv ℝ (f ∘ c.param)) x u v := by
      have he : (fun z => fderiv ℝ (g ∘ c.param) z (Complex.I • v)) =ᶠ[𝓝 x]
          fun z => fderiv ℝ (f ∘ c.param) z v := by
        filter_upwards [c.openDom.mem_nhds hx] with z hz
        rw [dg c z hz,df c z hz,patch_csmul]
        exact ((ho.1 c).2.2 z hz).2.1 _ _
      have spec (q : E → ℝ) (hq : ContDiffAt ℝ ∞ q x) (v : E) :
          fderiv ℝ (fun z => fderiv ℝ q z v) x u = fderiv ℝ (fderiv ℝ q) x u v := by
        have h : DifferentiableAt ℝ (fderiv ℝ q) x :=
          (hq.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
        exact DFunLike.congr_fun
          (((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp x h.hasFDerivAt).fderiv) u
      rw [← spec _ h₂,← spec _ h₁,he.fderiv_eq]
    simp only [ddc,HD,h₁.isSymmSndFDerivAt (by simp) b a,sub_self,zero_div,mul_zero]
  have hloc := (ComplexFiberBundle.Geometry.Mabuchi.ClassGeometry.kernelFromKahler
    om ho g hg).1.mp hflat
  let : LocallyConnectedSpace Y := ChartedSpace.locallyConnectedSpace (Coord n) Y
  apply patch_ext
  intro c x hx
  have he : g ∘ c.param =ᶠ[𝓝 x] fun _ => g (c.param x) := by
    filter_upwards [(c.hol _ hx).continuousAt (isOpen_connectedComponent.mem_nhds
      (mem_connectedComponent (x := c.param x)))] with z hz
    exact hloc _ _ hz
  have hz : om c x (Complex.I • patchField Z c x) = 0 := by
    rw [← patch_csmul,← dg c x hx,he.fderiv_eq]
    exact fderiv_const_apply _
  have ht : Complex.I • patchField Z c x = 0 := by
    by_contra hn
    have hpos := ((ho.1 c).2.2 x hx).2.2.1 _ hn
    rw [hz] at hpos
    exact (lt_irrefl _) hpos
  have hv := (smul_eq_zero.mp ht).resolve_left Complex.I_ne_zero
  rw [hv]
  unfold patchField
  exact (map_zero _).symm

/-- Smoothness in genuine finite-dimensional coordinates of the dual
space. Evaluation on the vectors of a basis supplies these coordinates. -/
def SmoothMoment (om : Forms n Y) (μ : Y → Module.Dual ℝ (hamiltonians om)) : Prop :=
  ∃ d : ℕ, ∃ b : Module.Basis (Fin d) ℝ (hamiltonians om),
    Continuous (fun y i => μ y (b i)) ∧
    ∀ c : Patch n Y, ContDiffOn ℝ ∞ (fun x i => μ (c.param x) (b i)) c.dom

def NormalizedMoment (om : Forms n Y) (μ : Y → Module.Dual ℝ (hamiltonians om)) : Prop :=
  ∀ Z : hamiltonians om,
    SmoothPotential (n := n) (fun y => μ y Z) ∧
    (∀ c : Patch n Y, ∀ x ∈ c.dom,
      fderiv ℝ (fun t => μ (c.param t) Z) x = om c x (patchField Z.val c x)) ∧
    ∀ y : Y, (∫ z in connectedComponent y, μ z Z ∂kahlerVolume om) = 0

/-- The inverse adjoint is a linear automorphism. It is characterized
here by the derivative of the conjugated flow k⁻¹ exp(tZ) k on Y. -/
def EquivariantMoment (H : LineAtlas n Y ι) (om : Forms n Y)
    (μ : Y → Module.Dual ℝ (hamiltonians om)) : Prop :=
  ∀ k : Bihol n Y, ∀ hk : Stabilizes H om k,
    Function.Bijective (inverseAdjoint k hk.1) ∧
    (∀ Z : hamiltonians om, ∀ F : HolFlow n Y, Generates Z.val F →
      ∀ c : Patch n Y, ∀ x ∈ c.dom,
        HasDerivAt (fun t => reader c (k.e.symm ((F.φ t).e (k.e (c.param x)))))
          (patchField (inverseAdjoint k hk.1 Z).val c x) 0) ∧
    ∀ y : Y, ∀ Z : hamiltonians om, μ (k.e y) Z = μ y (inverseAdjoint k hk.1 Z)

/-- Hamiltonian characterization of the polarized stabilizer. The
compact Kähler argument applies in particular to the given cscK form.
The finite-dimensional space in the dual is exactly the infinitesimal
action, and the result covers all components of Y and of the stabilizer. -/
theorem polarizedKillingPotentials (ho : Kahler om) (hH : InChernClass H om) :
    (∀ Z : holFields E Y, Infinitesimal H om Z ↔ Hamiltonian om Z) ∧
    (∀ Z : holFields E Y, Z ∈ hamiltonians om ↔ Infinitesimal H om Z) ∧
    FiniteDimensional ℝ (hamiltonians om) ∧
    ∃ μ : Y → Module.Dual ℝ (hamiltonians om), SmoothMoment om μ ∧
      NormalizedMoment om μ ∧ EquivariantMoment H om μ := by
  have : FiniteDimensional ℝ (holFields E Y) := fields_finite
  refine ⟨infinitesimal_iff ho hH,fun Z =>
    (mem_hamiltonians Z).trans (infinitesimal_iff ho hH Z).symm,inferInstance,?_⟩
  obtain ⟨⟨N,hN,_⟩,hnat⟩ := normalizedPrimitiveNaturality om ho
  let P := N.comp (exactContraction om)
  let μ (y : Y) : Module.Dual ℝ (hamiltonians om) :=
    (LinearMap.proj y).comp ((smoothFunctions n Y).subtype.comp P)
  have hμ (Z : hamiltonians om) : SmoothPotential (n := n) (fun y => μ y Z) := (P Z).property
  refine ⟨μ,?_,?_,?_⟩
  · let b := Module.finBasis ℝ (hamiltonians om)
    exact ⟨_,b,continuous_pi fun i => (hμ (b i)).1,
      fun c => contDiffOn_pi.mpr fun i => (hμ (b i)).2 c⟩
  · intro Z
    have h := hN (exactContraction om Z)
    exact ⟨hμ Z,fun c x hx => congrFun (congrFun h.1 c) ⟨x,hx⟩,h.2⟩
  · intro k hk
    refine ⟨inverseAdjoint_bijective k hk.1,fun Z _ hF => conjugate_velocity k Z.val hF,?_⟩
    intro y Z
    change (N (exactContraction om Z)).val (k.e y) =
      (N (exactContraction om (inverseAdjoint k hk.1 Z))).val y
    rw [inverseAdjoint_pull,hnat N hN k hk.1]
    rfl

end ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedKilling
end
