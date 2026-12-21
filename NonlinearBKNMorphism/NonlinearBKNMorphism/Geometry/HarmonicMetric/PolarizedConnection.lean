import NonlinearBKNMorphism.Geometry.HarmonicMetric.PolarizedHorizontal

/-!
# The symplectic lift of the polarized extension

Use local holomorphic evaluations of principal frames. A Chern
horizontal vector projects to the requested base vector and both
it and its complex rotation are tangent to the reduction. The mixed
curvature calculation and the dimension of the fibers identify its
image with the unique symplectic lift.
-/

noncomputable section
namespace NonlinearBKNMorphism.Polarized

open Filter Coupling.Global Subfibrations
open scoped ContDiff Manifold Topology
open NzLean.NonlinearHarmonicMetrics.NormalizedMabuchiPullback
open ComplexFiberBundle.Geometry.KahlerFibrations.ChernCircle

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Coord n) Y]
    [MeasurableSpace Y] {κ : Type*} {L : LineAtlas n Y κ} {om : Forms n Y}
    {A X : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedSpace ℂ A]
    [IsScalarTower ℝ ℂ A] [TopologicalSpace X] [ChartedSpace A X]
    {Q : Bochner.Line.Atlas A X} {S : Type*} [TopologicalSpace S] {π : X → S}

local notation "E" => Coord n


/-- Realizing a tangent vector by a curve in a specified reduction
chart requires only differentiability of the inclusion. -/
theorem Through.of_tangent {V T : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup T] [NormedSpace ℝ T] {U : Set T} {x : V} {i : V → T}
    (hi : DifferentiableAt ℝ i x) (hu : ∀ᶠ y in 𝓝 x, i y ∈ U) (w : V) :
    Through U (i x) (fderiv ℝ i x w) := by
  let c := fun t : ℝ => x + t • w
  have h : HasDerivAt c w 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const w).const_add x
  have he : c 0 = x := by simp [c]
  exact ⟨i ∘ c,congrArg i he,hi.hasFDerivAt.comp_hasDerivAt_of_eq 0 h he.symm,
    h.continuousAt.eventually (by rwa [he])⟩

namespace Reduction


variable [BorelSpace Y] [IsManifold 𝓘(ℂ,Coord n) ∞ Y] [CompactSpace Y] [T2Space Y]
    [FiniteDimensional ℂ A] [IsManifold 𝓘(ℂ,A) 1 X]
    (R : Reduction π Q L om)
    {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [ChartedSpace B S]
    (hπ : ContMDiff 𝓘(ℝ,A) 𝓘(ℝ,B) ∞ π)
    (ρ : SmoothPartitionOfUnity S 𝓘(ℝ,B) S Set.univ) (hρ : ρ.IsSubordinate R.U)
    {f : κ → Y → ℝ} (ho : Kahler om) (hf : Metric L f) (he : ChernEquals L om f)

variable {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T] [NormedSpace ℂ T]
    [IsScalarTower ℝ ℂ T]

local notation "Z" => T × Coord n


open Graphs.Hamiltonian

/-- The presentation of a lift in a principal frame. The map q is the
local holomorphic evaluation of the associated bundle, and a gives the
corresponding scalar in the linearized line. -/
def Presented (R : Reduction π Q L om) (T : Type*) [NormedAddCommGroup T]
    [NormedSpace ℝ T] [NormedSpace ℂ T] [IsScalarTower ℝ ℂ T]
    (u : X → B → A) : Prop :=
  ∀ x b, ∃ (p v : T) (z : Coord n) (U : Set T) (V : Set (Coord n)) (j : κ)
    (q : T × Coord n → X) (a : T × Coord n → ℂ) (c : Patch n Y),
    ContMDiffAt 𝓘(ℂ,T × E) 𝓘(ℂ,A) ∞ q (p,z) ∧ ContDiffAt ℂ ∞ a (p,z) ∧
    Through U p v ∧ Through U p (Complex.I • v) ∧
    z ∈ c.dom ∧ V ∈ 𝓝 z ∧ q (p,z) = x ∧
    (∀ᶠ y in 𝓝 z, q (p,y) = R.embed (π x) (c.param y)) ∧
    (∀ᶠ r in 𝓝 p, r ∈ U → ∃ s, R.InFrame s (q (p,z)) j c.param V
      (fun y => q (r,y)) (fun y => a (r,y))) ∧
    D (T × E) A q (p,z) (v,0) = u x b

/-- Characterization by vertical orthogonality, including uniqueness. -/
def Symplectic (π : X → S) (u : X → B → A) (Ω : TwoForm A X) : Prop :=
  ∀ x b w, w = u x b ↔ D A B π x w = b ∧
    ∀ a, D A B π x a = 0 → val Ω x ![w,a] = 0

private theorem orthogonal_unique (F : A →L[ℝ] B) (J : Coord n →L[ℝ] A)
    (Ω : Coupling.TwoForm A) (b : B)
    (hd : Module.finrank ℝ A = Module.finrank ℝ B + Module.finrank ℝ (Coord n))
    (hs : Function.Surjective F) (hv : ∀ v, F (J v) = 0)
    (hp : ∀ v, v ≠ 0 → 0 < Ω ![J v,J (Complex.I • v)])
    (u : A) (hu : F u = b) (ho : ∀ v, Ω ![u,J v] = 0) (w : A) :
    w = u ↔ F w = b ∧ ∀ a, F a = 0 → Ω ![w,a] = 0 := by
  let : FiniteDimensional ℝ A := Module.Finite.trans (R := ℝ) ℂ A
  have hi : Function.Injective J := by
    intro v t he
    apply sub_eq_zero.mp
    by_contra h
    have hh := hp (v-t) h
    rw [map_sub,he,sub_self] at hh
    rw [ContinuousAlternatingMap.map_coord_zero _ 0] at hh
    · exact (lt_irrefl _ hh)
    · rfl
  have hv' : LinearMap.range J.toLinearMap ≤ LinearMap.ker F.toLinearMap := by
    rintro _ ⟨v,rfl⟩
    exact hv v
  have he : LinearMap.range J.toLinearMap = LinearMap.ker F.toLinearMap := by
    apply Submodule.eq_of_le_of_finrank_le hv'
    have ht := LinearMap.finrank_range_add_finrank_ker F.toLinearMap
    rw [LinearMap.range_eq_top.mpr hs,finrank_top] at ht
    rw [LinearMap.finrank_range_of_inj (f := J.toLinearMap) hi]
    omega
  constructor
  · rintro rfl
    refine ⟨hu,fun a ha => ?_⟩
    obtain ⟨v,rfl⟩ := (show a ∈ LinearMap.range J.toLinearMap from he.symm ▸
      (show a ∈ LinearMap.ker F.toLinearMap from ha))
    exact ho v
  · rintro ⟨hw,hw'⟩
    have hm : w - u ∈ LinearMap.ker F.toLinearMap := by
      change F (w-u) = 0
      rw [map_sub,hw,hu,sub_self]
    rw [← he] at hm
    obtain ⟨v,hv'⟩ := hm
    change J v = w - u at hv'
    by_contra h
    have hne : v ≠ 0 := fun hz => h (sub_eq_zero.mp (hv'.symm.trans (by rw [hz,map_zero])))
    have hpos := hp v hne
    let a := J (Complex.I • v)
    change 0 < bilinear Ω (J v) a at hpos
    have h₁ : bilinear Ω w a = 0 := hw' a (hv _)
    have h₂ : bilinear Ω u a = 0 := ho _
    rw [hv',map_sub,LinearMap.sub_apply,h₁,h₂,sub_self] at hpos
    exact lt_irrefl _ hpos

include ho he in
theorem symplectic (u : X → B → A) (hu : R.Presented T u)
    (hr : ∀ x b, D A B π x (u x b) = b)
    (hd : Module.finrank ℝ A = Module.finrank ℝ B + Module.finrank ℝ (Coord n)) :
    Symplectic π u (R.metric hπ ρ hρ hf).c₁ := by
  intro x b w
  obtain ⟨p,v,z,U,V,j,q,a,c,hq,ha,hv,hi,hz,hV,hx,hc,hf',hvb⟩ := hu x b
  let F := R.embed (π x) ∘ c.param
  have hs : F z = x := hc.self_of_nhds.symm.trans hx
  have hF : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,A) ∞ F z :=
    (holomorphic_smooth (R.hol _) _).comp z ((holomorphic_smoothOn c.openDom
      (fun y hy => (c.hol _ hy).mdifferentiableWithinAt)).contMDiffAt (c.openDom.mem_nhds hz))
  have hv' (t : E) : D A B π x (D E A F z t) = 0 := by
    have hh : π ∘ F = fun _ => π x := funext fun _ => R.fiber _ _
    have hd' := mfderiv_comp z ((hπ (F z)).mdifferentiableAt (by simp))
      ((smoothAt_of_complex hF).mdifferentiableAt (by simp))
    have h₀ : D A B π (F z) (D E A F z t) = 0 := by
      rw [hh,mfderiv_const] at hd'
      exact (DFunLike.congr_fun hd' t).symm
    rwa [hs] at h₀
  let Ω := (R.metric hπ ρ hρ hf).c₁
  have hp (t : E) (ht : t ≠ 0) : 0 < val Ω x ![D E A F z t,D E A F z (Complex.I • t)] := by
    have hh : val Ω (F z) ![D E A F z t,D E A F z (Complex.I • t)] = om c z t (Complex.I • t) :=
      R.restricts hπ ρ hρ hf he _ c z hz t _
    rw [hs] at hh
    rw [hh]
    exact ((ho.1 c).2.2 _ hz).2.2.1 t ht
  apply orthogonal_unique (D A B π x) (D E A F z) (val Ω x) b hd
    (fun b => ⟨u x b,hr x b⟩) hv' hp (u x b) (hr x b) _ w
  intro t
  have hj : D Z A q (p,z) (0,t) = D E A F z t := by
    let b := (ContinuousLinearMap.inr ℝ T E)
    have hm : HasFDerivAt (Prod.mk p) b z :=
      (hasFDerivAt_const (𝕜 := ℝ) p z).prodMk (hasFDerivAt_id z)
    have ht : q ∘ Prod.mk p =ᶠ[𝓝 z] F := hc
    have d := mfderiv_comp z ((smoothAt_of_complex hq).mdifferentiableAt (by simp))
      hm.differentiableAt.mdifferentiableAt
    rw [ht.mfderiv_eq,mfderiv_eq_fderiv,hm.fderiv] at d
    exact (DFunLike.congr_fun d t).symm
  have hm := R.horizontal hπ ρ hρ ho hf he hq ha hv hi hV (c.hol z hz).continuousAt hf' t
  rwa [hx,hvb,hj] at hm

variable [T2Space S] [SigmaCompactSpace S] [FiniteDimensional ℝ B] [IsManifold 𝓘(ℝ,B) ∞ S]

include hπ ho in
/-- A single representative of the polarization has the prescribed
metric on every fiber and induces exactly the given lift. -/
theorem exists_symplectic (hL : InChernClass L om)
    (u : X → B → A) (hu : R.Presented T u)
    (hr : ∀ x b, D A B π x (u x b) = b)
    (hd : Module.finrank ℝ A = Module.finrank ℝ B + Module.finrank ℝ (Coord n)) :
    ∃ Ω : TwoForm A X, SmoothTwo Ω ∧ ClosedTwo Ω ∧ TypeEleven (Bochner.baseComplex A X) Ω ∧
      Bochner.ExactTwo (Ω - Q.c₁) ∧ R.Restricts Ω ∧ Symplectic π u Ω := by
  obtain ⟨g,hg,he'⟩ := chern_metric ho hL
  obtain ⟨χ,hχ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ,B)
    isClosed_univ R.U R.opened (fun s _ => Set.mem_iUnion.mpr ⟨s,R.center s⟩)
  let K := R.metric hπ χ hχ hg
  exact ⟨K.c₁,K.smooth_c₁,K.closed_c₁,K.type_c₁,K.c₁_metric_exact Q rfl rfl,
    R.restricts hπ χ hχ hg he',R.symplectic hπ χ hχ ho hg he' u hu hr hd⟩

end Reduction
end NonlinearBKNMorphism.Polarized
