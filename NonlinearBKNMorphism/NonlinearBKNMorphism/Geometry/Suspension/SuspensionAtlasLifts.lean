import NonlinearBKNMorphism.Geometry.Suspension.SuspensionAtlasCore
import NonlinearBKNMorphism.Geometry.Suspension.SuspensionRepresentation

/-! # Horizontal lifts in the flat bundle core of a suspension -/

noncomputable section
open CategoryTheory Set Topology Filter
open scoped Manifold
namespace NonlinearHodge.PaperGeometry.Suspension.DeckAtlas

open FlatCharts
universe u
variable {B E Γ : Type u} [TopologicalSpace B] [TopologicalSpace E] [Group Γ]
    [MulAction Γ E] [TopologicalSpace Γ] [DiscreteTopology Γ]
    {p : E → B} {inv : ∀ a : Γ, ∀ e : E, p (a • e) = p e}
    (A : DeckAtlas p inv) (M : Action ComplexManifold.{u} Γ)

theorem sheet_neighborhood (hp : Continuous p) (i : B) (e : E) (h : p e ∈ A.domain i) :
    ∀ᶠ w in 𝓝 e, p w ∈ A.domain i ∧ A.sheet i w = A.sheet i e := by
  let U := p ⁻¹' (A.domain i : Set B)
  let d (z : U) := ((A.chart i).product z).2
  let V := d ⁻¹' {A.sheet i e}
  have ho : IsOpen U := (A.domain i).isOpen.preimage hp
  have hv : IsOpen V := (isOpen_discrete _).preimage (A.chart i).product.continuous_toFun.snd
  have he : e ∈ Subtype.val '' V := ⟨⟨e,h⟩,(A.sheet_on i e h).symm,rfl⟩
  filter_upwards [(ho.isOpenEmbedding_subtypeVal.isOpenMap V hv).mem_nhds he] with w hw
  obtain ⟨z,hz,rfl⟩ := hw
  exact ⟨z.property, (A.sheet_on i _ z.property).trans hz⟩

local notation "X" => A.suspensionAtlasBundle M
local notation "P" => horizontalCore (AtlasBundle.core (suspensionAtlasBundle A M)) (AtlasBundle.flat (suspensionAtlasBundle A M))
local notation "H" => horizontal_isCoveringMap (AtlasBundle.core (suspensionAtlasBundle A M)) (AtlasBundle.flat (suspensionAtlasBundle A M))

/-- Following a lift in E with fixed original fiber value gives a point
of the horizontal covering defined by the new bundle core. -/
def plaquePoint (y : M.V.carrier) (e : E) : (P).TotalSpace :=
  ⟨p e,⟨(M.ρ (A.sheet (p e) e)⁻¹).asHom.toFun y⟩⟩

theorem continuous_plaquePoint (hp : Continuous p) (y : M.V.carrier) :
    Continuous (A.plaquePoint M y) := by
  let := actionOnPoints M
  apply continuous_iff_continuousAt.2
  intro e
  apply (FiberBundle.continuousAt_totalSpace (Plaque (X).fiber.carrier) (A.plaquePoint M y)).2
  refine ⟨hp.continuousAt, ?_⟩
  let v : Plaque M.V.carrier := ⟨(A.sheet (p e) e)⁻¹ • y⟩
  have label (w : E) (hw : p w ∈ A.domain (p e)) :
      (((P).localTriv (p e)) (A.plaquePoint M y w)).2 = Plaque.mk ((A.sheet (p e) w)⁻¹ • y) := by
    apply congrArg Plaque.mk
    change (A.change (p w) (p e) (p w))⁻¹ • ((A.sheet (p w) w)⁻¹ • y) = _
    rw [A.sheet_change (p w) (p e) w (A.mem _) hw, mul_inv_rev, mul_smul]
  change ContinuousAt (fun w => (((P).localTriv (p e)) (A.plaquePoint M y w)).2) e
  apply (show ContinuousAt (fun _ : E => v) e from continuousAt_const).congr_of_eventuallyEq
  filter_upwards [A.sheet_neighborhood hp (p e) e (A.mem _)] with w hw
  rw [label w hw.1, hw.2]

variable (cover : IsCoveringMap p)

theorem suspensionCore_endpoint {s t : B} (γ : Path s t) (a : CoverFiber p s) (y : M.V.carrier) :
    (X).endpoint γ ((M.ρ (A.sheet s a.val)⁻¹).asHom.toFun y) =
      (M.ρ (A.sheet t (coverEndpoint cover γ a).val)⁻¹).asHom.toFun y := by
  let y₀ := (M.ρ (A.sheet s a.val)⁻¹).asHom.toFun y
  let u := pointFrame M.V (X).core (X).flat s y₀
  let η := (coverLift cover γ a).map (A.continuous_plaquePoint M cover.continuous y)
  have law : A.plaquePoint M y a.val = u.val := by
    change (⟨p a.val,⟨(M.ρ (A.sheet (p a.val) a.val)⁻¹).asHom.toFun y⟩⟩ : (P).TotalSpace) =
      ⟨s,⟨(M.ρ (A.sheet s a.val)⁻¹).asHom.toFun y⟩⟩
    rw [a.property]
  let η' := η.cast law.symm rfl
  have eq := coverEndpoint_of_lift H γ u η' (projects_coverLift cover γ a)
  have last := congrArg (fun z : (P).TotalSpace => z.2.point) eq
  change (X).endpoint γ y₀ = (M.ρ (A.sheet (p (coverEndpoint cover γ a).val)
    (coverEndpoint cover γ a).val)⁻¹).asHom.toFun y at last
  rw [(coverEndpoint cover γ a).property] at last
  exact last

variable [ContinuousConstSMul Γ E]
  (frame : (s : B) → CoverFiber p s)
  (free : ∀ s (a : Γ), a • (frame s).val = (frame s).val → a = 1)
  (transitive : ∀ s (c : CoverFiber p s), ∃ a : Γ, a • (frame s).val = c.val)

/-- The transport calculated from the geometric bundle core equals the
suspension transport up to the holomorphic change to the chosen fiber frame. -/
def suspensionCoreComparison : representedTransport cover inv frame free transitive M ≅ (X).transport :=
  NatIso.ofComponents (fun b => (M.ρAut (A.sheet b.as (frame b.as).val)⁻¹).asIso) (by
    intro s t a
    rw [representedTransport_map]
    induction a using Quotient.inductionOn with
    | h γ =>
      apply ComplexManifold.HolomorphicMap.ext
      intro y
      change M.V.carrier at y
      let := actionOnPoints M
      let d := displacement cover frame transitive γ
      change (A.sheet t.as (frame t.as).val)⁻¹ • (d⁻¹ • y) =
        (X).endpoint γ ((M.ρ (A.sheet s.as (frame s.as).val)⁻¹).asHom.toFun y)
      rw [A.suspensionCore_endpoint M cover γ (frame s.as) y,
        ← displacement_spec cover frame transitive γ, A.sheet_smul t.as (frame t.as).val
          (by rw [(frame t.as).property]; exact A.mem _) d, mul_inv_rev]
      exact (mul_smul _ _ _).symm)

end NonlinearHodge.PaperGeometry.Suspension.DeckAtlas
