import NonlinearBKNMorphism.Geometry.Correspondence.BundleHamiltonian
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

/-!
# Bianchi identity and the closed correction in Corollary 4.6

For horizontal lifts of commuting base directions the curvature is
their manifold Lie bracket. Jacobi applies on the entire fiber. This
allows a fiberwise comoment to be used without assuming that its value
is determined by the germ of a vector field at a single point.
-/

noncomputable section
namespace NonlinearBKNMorphism.Coupling.Global

open Filter Set Sections Subfibrations VectorField
open scoped Manifold ContDiff Topology

universe u v w z

variable {B V : Type u} {X : Type v} {S : Type w}
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace X] [ChartedSpace (B × V) X]
  [TopologicalSpace S] [ChartedSpace B S]

variable {f : X → S} {M : X → Coupling.TwoForm B}

variable [IsManifold 𝓘(ℝ,B) ∞ S] [IsManifold 𝓘(ℝ,B × V) ∞ X]

namespace Coordinates

variable (H : RealConnection B V f) {s : S} (d : Coordinates B V f s) {x : X}
    {r : S} (hx : f x ∈ (chartAt B r).source) (a : B)

include H hx in
private theorem axis_change (hc : f x ∈ d.c.base) :
    ContMDiffAt 𝓘(ℝ,B × V) 𝓘(ℝ,B) ∞
      (fun y => D B B d.c.k (f y) (baseAxis r a (f y))) x := by
  let k := chartAt B r
  have cf : ContMDiffOn 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ k k.source := contMDiffOn_chart
  have ci : ContMDiffOn 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ k.symm k.target := contMDiffOn_chart_symm
  have h₁ := (cf.contMDiffAt (k.open_source.mem_nhds hx)).comp x (H.smoothProjection x)
  have h₂ := ci.contMDiffAt (k.open_target.mem_nhds (k.map_source hx))
  have h₃ : ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ d.c.k (f x) := by
    exact d.c.sectionSmooth.contMDiffAt (d.c.baseOpen.mem_nhds hc)
  have h₄ : ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,B) ∞ d.c.k (k.symm (k (f x))) := by
    rw [k.left_inv hx]; exact h₃
  have h := contMDiffAt_iff_contDiffAt.mp (h₄.comp _ h₂)
  have hs := (contMDiffAt_iff_contDiffAt.mpr (h.fderiv_right (m := ∞) (by simp))).comp x h₁
  apply (hs.clm_apply (contMDiffAt_const (c := a))).congr_of_eventuallyEq
  filter_upwards [(H.smoothProjection x).continuousAt.eventually
    (k.open_source.eventually_mem hx), (H.smoothProjection x).continuousAt.eventually
    (d.c.baseOpen.eventually_mem hc)] with y hy hy₂
  have hd : MDifferentiableAt 𝓘(ℝ,B) 𝓘(ℝ,B) d.c.k (k.symm (k (f y))) := by
    rw [k.left_inv hy]
    exact (d.c.sectionSmooth.contMDiffAt (d.c.baseOpen.mem_nhds hy₂)).mdifferentiableAt
      (by simp)
  have hj := (ci.contMDiffAt (k.open_target.mem_nhds (k.map_source hy))).mdifferentiableAt
    (by simp)
  have e := mfderiv_comp (k (f y)) hd hj
  rw [mfderiv_eq_fderiv] at e
  have eq : fderiv ℝ (d.c.k ∘ k.symm) (k (f y)) a =
      D B B d.c.k (k.symm (k (f y))) (D B B k.symm (k (f y)) a) :=
    DFunLike.congr_fun e a
  rw [k.left_inv hy] at eq
  exact eq.symm

include hx in
theorem smooth_axis (hc : f x ∈ d.c.base) (hq : x ∈ d.q.source)
    (ht : d.q x ∈ d.c.O ×ˢ d.c.Df) :
    ContMDiffAt 𝓘(ℝ,B × V) (𝓘(ℝ,B × V).prod 𝓘(ℝ,B × V)) ∞
      (fun y => (⟨y,horizontalAxis H r a y⟩ : TangentBundle 𝓘(ℝ,B × V) X)) x := by
  let u (y : X) := D B B d.c.k (f y) (baseAxis r a (f y))
  let v (y : X) : TangentSpace 𝓘(ℝ,B × V) y :=
    D (B × V) (B × V) d.c.p (d.q y) (u y,0)
  let w (y : X) := v y - H.lift y (D (B × V) B f y (v y))
  have hu : ContMDiffAt 𝓘(ℝ,B × V) 𝓘(ℝ,B) ∞ u x := d.axis_change H hx a hc
  have hr := d.reg.contMDiffAt (d.q.open_source.mem_nhds hq)
  have hu' : ContMDiffAt 𝓘(ℝ,B × V) (𝓘(ℝ,B × V).prod 𝓘(ℝ,B × V)) ∞
      (fun y => (⟨d.q y,(u y,0)⟩ : TangentBundle 𝓘(ℝ,B × V) (B × V))) x := by
    refine Bundle.contMDiffAt_totalSpace_iff.mpr ⟨hr,?_⟩
    simpa only [trivializationAt_model_space_apply] using!
      (hu.prodMk_space (contMDiffAt_const (c := (0 : V))))
  have hv : ContMDiffAt 𝓘(ℝ,B × V) (𝓘(ℝ,B × V).prod 𝓘(ℝ,B × V)) ∞
      (fun y => (⟨y,v y⟩ : TangentBundle 𝓘(ℝ,B × V) X)) x := by
    apply (((d.p_smooth ht).contMDiffAt_tangentMap (X := ⟨d.q x,(u x,0)⟩)
      (m := ∞) (by simp)).comp x hu').congr_of_eventuallyEq
    filter_upwards [d.q.open_source.mem_nhds hq] with y hy
    have he : d.c.p (d.q y) = y := by rw [d.inv, d.q.left_inv hy]
    exact congrArg (fun z => (⟨z,v y⟩ : TangentBundle 𝓘(ℝ,B × V) X)) he.symm
  have hw : ContMDiffAt 𝓘(ℝ,B × V) (𝓘(ℝ,B × V).prod 𝓘(ℝ,B × V)) ∞
      (fun y => (⟨y,w y⟩ : TangentBundle 𝓘(ℝ,B × V) X)) x :=
    (H.smooth _).comp x hv
  apply (hv.sub_section (s := v) (t := w) hw).congr_of_eventuallyEq
  filter_upwards [d.q.open_source.mem_nhds hq, hr.continuousAt.eventually
    ((d.c.openO.prod d.c.openDf).eventually_mem ht),
    (H.smoothProjection x).continuousAt.eventually (d.c.baseOpen.eventually_mem hc)]
    with y hy hy' hb
  have he : d.c.p (d.q y) = y := by rw [d.inv,d.q.left_inv hy]
  have eq : (d.q y).1 = d.c.k (f y) := by
    have eq : f (d.c.p (d.q y)) = d.c.j (d.q y).1 := d.c.projection hy'
    rw [he] at eq
    rw [eq,d.k,d.j,(chartAt B d.center).right_inv (d.base hy'.1)]
  have id' := (d.c.right.eventuallyEq_of_mem (d.c.baseOpen.mem_nhds hb)).mfderiv_eq
    (I := 𝓘(ℝ,B)) (I' := 𝓘(ℝ,B))
  rw [mfderiv_comp _ ((d.c.parametrization.contMDiffAt (d.c.openO.mem_nhds
    (d.c.sectionMap hb))).mdifferentiableAt (by simp))
    ((d.c.sectionSmooth.contMDiffAt (d.c.baseOpen.mem_nhds hb)).mdifferentiableAt (by simp)),
    mfderiv_id] at id'
  have dp : D (B × V) B f y (v y) = baseAxis r a (f y) := by
    have h := d.c.projection_derivative H.smoothProjection _ hy' (u y,0)
    rw [he,eq] at h
    exact h.trans (DFunLike.congr_fun id' (baseAxis r a (f y)))
  change (⟨y,H.lift y (baseAxis r a (f y))⟩ : TangentBundle 𝓘(ℝ,B × V) X) =
    ⟨y,v y - (v y - H.lift y (D (B × V) B f y (v y)))⟩
  rw [sub_sub_cancel,dp]

end Coordinates

/-- The curvature on commuting coordinate vectors. -/
def curvatureAxis (H : RealConnection B V f) (r : S) (a b : B) :=
  mlieBracket 𝓘(ℝ,B × V) (horizontalAxis H r a) (horizontalAxis H r b)

/-- A comoment evaluated on vector fields on the entire fiber.
Its domain can be any subspace of vertical fields containing the
required curvature fields and preserved by covariant differentiation. -/
structure FiberComoment (B V : Type u) [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {X : Type v} {S : Type w}
    [TopologicalSpace X] [ChartedSpace (B × V) X]
    [TopologicalSpace S] [ChartedSpace B S] (f : X → S) where
  space : (s : S) → Submodule ℝ ({x : X // f x = s} → B × V)
  vertical : ∀ s, ∀ Y ∈ space s, ∀ x, D (B × V) B f x.val (Y x) = 0
  μ : (x : X) → space (f x) →ₗ[ℝ] ℝ

namespace FiberComoment

variable (c : FiberComoment B V f)
    (Y : (x : X) → TangentSpace 𝓘(ℝ,B × V) x) (H : RealConnection B V f)

/-- Restriction to one fiber retains the tangent values at every point. -/
def along (f : X → S) (Y : (x : X) → TangentSpace 𝓘(ℝ,B × V) x) (s : S)
    (x : {x : X // f x = s}) : B × V := Y x.val

def value (x : X) : ℝ := by
  classical
  exact if h : along f Y (f x) ∈ c.space (f x) then c.μ x ⟨_,h⟩ else 0

omit [IsManifold 𝓘(ℝ,B × V) ∞ X] [IsManifold 𝓘(ℝ,B) ∞ S] in
theorem value_eq {x : X} (h : along f Y (f x) ∈ c.space (f x)) :
    c.value Y x = c.μ x ⟨_,h⟩ := by
  classical
  simp [value,h]

/-- A smooth local family of fields in the comoment domain. -/
def Admissible (r : S) : Prop :=
  ∀ x, f x ∈ (chartAt B r).source →
    ContMDiffAt 𝓘(ℝ,B × V) (𝓘(ℝ,B × V).prod 𝓘(ℝ,B × V)) ∞
      (fun y => (⟨y,Y y⟩ : TangentBundle 𝓘(ℝ,B × V) X)) x ∧
      along f Y (f x) ∈ c.space (f x)

/-- The two-form along f is the comoment of the curvature. -/
def Represents (M : X → Coupling.TwoForm B) : Prop :=
  ∀ r a b x, f x ∈ (chartAt B r).source →
    along f (curvatureAxis H r a b) (f x) ∈ c.space (f x) ∧
    coefficients f M r x ![a,b] = c.value (curvatureAxis H r a b) x

/-- Smoothness and the vertical Hamiltonian equation applied to
all local families in the domain of the comoment. -/
def HamiltonianLaw (Ω : Subfibrations.TwoForm (B × V) X) : Prop :=
  ∀ r Y, c.Admissible Y r → ∀ x, f x ∈ (chartAt B r).source →
    ContMDiffAt 𝓘(ℝ,B × V) 𝓘(ℝ,ℝ) ∞ (c.value Y) x ∧
      ∀ v : B × V, D (B × V) B f x v = 0 →
        D (B × V) ℝ (c.value Y) x v = -val Ω x ![Y x,v]

/-- Assumption 4.2 (3), restricted to coordinate vector fields on
the base, with preservation of the domain of the comoment. -/
def Parallel : Prop :=
  ∀ r a Y, c.Admissible Y r → ∀ x, f x ∈ (chartAt B r).source →
    let Z := mlieBracket 𝓘(ℝ,B × V) (horizontalAxis H r a) Y
    along f Z (f x) ∈ c.space (f x) ∧
      D (B × V) ℝ (c.value Y) x (horizontalAxis H r a x) = c.value Z x

end FiberComoment



open NzLean.ComplexGeometry.Definition21 NzLean.DifferentialGeometry.Bundle214

variable {E F : Type u} {Z : Type v} {N : Type w} {Y : Type z}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace Z] [T2Space Z] [SecondCountableTopology Z]
  [ChartedSpace (E × F) Z] [IsManifold 𝓘(ℝ, E × F) ∞ Z]
  [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
  [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) 1 N]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace F Y] [IsManifold 𝓘(ℝ, F) ∞ Y]
  (P : ComplexFiberBundleOver E F Z N Y)

  [IsManifold 𝓘(ℝ,E) ∞ N]


variable {P} {K : RealConnection E F P.f} {W : Subfibrations.TwoForm (E × F) Z}
  {U : Z → Coupling.TwoForm E} [FiniteDimensional ℝ E]


variable {c : FiberComoment E F P.f}

omit [FiniteDimensional ℝ E] in
theorem horizontal_smooth {r : N} {x : Z} (hx : P.f x ∈ (chartAt E r).source) (a : E) :
    ContMDiffAt 𝓘(ℝ,E × F) (𝓘(ℝ,E × F).prod 𝓘(ℝ,E × F)) ∞
      (fun y => (⟨y,horizontalAxis K r a y⟩ : TangentBundle 𝓘(ℝ,E × F) Z)) x := by
  obtain ⟨d,h⟩ := bundle_coordinates P (P.f x) ⟨x,rfl⟩
  obtain ⟨z,hz,e⟩ := h.self_of_nhds
  let t := (d.c.k (P.f x),z)
  have ht : t ∈ d.c.O ×ˢ d.c.Df := ⟨d.c.sectionMap d.c.mem,hz⟩
  have he : d.c.p t = x := e
  apply d.smooth_axis K hx a d.c.mem
  · have hs := d.source ht
    rwa [he] at hs
  · have eq : d.q x = t := (congrArg d.q he.symm).trans (d.read ht)
    rwa [eq]

variable (rep : c.Represents K U)

include rep in
theorem FiberComoment.curvature_admissible (r : N) (a b : E) :
    c.Admissible (curvatureAxis K r a b) r := by
  intro x hx
  refine ⟨?_,(rep r a b x hx).1⟩
  let _ : IsManifold 𝓘(ℝ,E × F) (minSmoothness ℝ 2) Z := by
    simp [minSmoothness,show IsRCLikeNormedField ℝ from inferInstance]
    infer_instance
  let _ : IsManifold 𝓘(ℝ,E × F) ((⊤ : ℕ∞) + 1) Z := by simp; infer_instance
  exact (horizontal_smooth (K := K) hx a).mlieBracket_vectorField
    (horizontal_smooth (K := K) hx b) (m := ⊤) (n := ⊤)
    (by simp [minSmoothness,show IsRCLikeNormedField ℝ from inferInstance])

/-- Bianchi in a commuting coordinate frame. The equality is one of
fields on a whole fiber and can therefore be evaluated by a linear
comoment, including a normalized one. -/
theorem fiber_bianchi (r : N) (a b e : E) (s : N) (hs : s ∈ (chartAt E r).source) :
    let Y := fun u v w => mlieBracket 𝓘(ℝ,E × F) (horizontalAxis K r u)
      (curvatureAxis K r v w)
    FiberComoment.along P.f (Y a b e) s =
      -FiberComoment.along P.f (Y e a b) s + FiberComoment.along P.f (Y b a e) s := by
  let _ : IsManifold 𝓘(ℝ,E × F) (minSmoothness ℝ 3) Z := by
    simp [minSmoothness,show IsRCLikeNormedField ℝ from inferInstance]
    infer_instance
  have hmin : minSmoothness ℝ 2 ≤ ∞ := by
    simp [minSmoothness,show IsRCLikeNormedField ℝ from inferInstance]
  funext x
  have hx : P.f x.val ∈ (chartAt E r).source := by rw [x.property]; exact hs
  have h := leibniz_identity_mlieBracket_apply
    ((horizontal_smooth (K := K) hx a).of_le hmin)
    ((horizontal_smooth (K := K) hx b).of_le hmin)
    ((horizontal_smooth (K := K) hx e).of_le hmin)
  rw [mlieBracket_swap_apply (W := horizontalAxis K r e)
    (V := mlieBracket 𝓘(ℝ,E × F) (horizontalAxis K r a) (horizontalAxis K r b))] at h
  exact h

variable (par : c.Parallel K)

include rep par in
theorem FiberComoment.bianchi (r : N) (a b e : E) (x : Z)
    (hx : P.f x ∈ (chartAt E r).source) :
    let L := fun u v w => c.value (mlieBracket 𝓘(ℝ,E × F) (horizontalAxis K r u)
      (curvatureAxis K r v w)) x
    L a b e = -L e a b + L b a e := by
  let Y := fun u v w => mlieBracket 𝓘(ℝ,E × F) (horizontalAxis K r u)
    (curvatureAxis K r v w)
  have h (u v w : E) : along P.f (Y u v w) (P.f x) ∈ c.space (P.f x) :=
    (par r u _ (curvature_admissible rep r v w) x hx).1
  let y (u v w : E) : c.space (P.f x) := ⟨_,h u v w⟩
  have eq : y a b e = -y e a b + y b a e :=
    Subtype.ext (fiber_bianchi (K := K) r a b e _ hx)
  have m := congrArg (c.μ x) eq
  rw [map_add,map_neg] at m
  dsimp only
  rw [value_eq _ _ (h a b e),value_eq _ _ (h e a b),value_eq _ _ (h b a e)]
  exact m

variable (law : c.HamiltonianLaw W)

include rep in
omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ N] in
theorem FiberComoment.coefficients_eq (r : N) (a b : E) {x : Z}
    (hx : P.f x ∈ (chartAt E r).source) :
    (fun y => coefficients P.f U r y ![a,b]) =ᶠ[𝓝 x] c.value (curvatureAxis K r a b) :=
  ((P.smooth x).continuousAt.eventually ((chartAt E r).open_source.eventually_mem hx)).mono
    fun _ hy => (rep r a b _ hy).2

include rep law in
theorem FiberComoment.curvature_hamiltonian : CurvatureHamiltonian K W U := by
  intro r x hx a b v hv
  have h := (coefficients_eq rep r a b hx).mfderiv_eq
    (I := 𝓘(ℝ,E × F)) (I' := 𝓘(ℝ,ℝ))
  exact (DFunLike.congr_fun h v).trans
    ((law _ _ (curvature_admissible rep r a b) x hx).2 v hv)

end NonlinearBKNMorphism.Coupling.Global
