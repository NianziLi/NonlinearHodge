import ComplexFiberBundle.Geometry.HodgeVariation.Betti.SemisimpleBettiAtlas
import ComplexFiberBundle.Geometry.HodgeVariation.Charts.SemisimpleAtlasHolomorphic

/-! # Holomorphic projection and horizontal germs in the Betti atlas

We use the original topology throughout. The real splitting is expressed
in the original Dolbeault charts. Differentiating a horizontal section in
the new complex atlas gives a complex splitting there.
-/

noncomputable section

open Filter
open scoped Manifold ContDiff Topology

namespace NonlinearHodge.PaperGeometry.SemisimpleEnergy.VariationAtlas

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2600000

universe u v w
attribute [local instance] Submersion.underlyingRealManifold

variable {S : ComplexManifold.{u}} {D : HiggsMorphisms.Object S} {ι : Type w}
  (a : VariationAtlas.{u,v,w} D ι) (h : a.SmoothPatches)

local notation "IX" => 𝓘(ℝ,D.total.model)
local notation "IB" => 𝓘(ℝ,S.model)
local notation "JB" => 𝓘(ℂ,S.model)

abbrev bettiSpace : ComplexManifold.{u} := (a.bettiAtlas h).manifold

local notation "JA" => 𝓘(ℂ,ComplexManifold.model (a.bettiSpace h))

/-- The original projection is holomorphic for the constructed atlas. -/
def bettiProjection : ComplexManifold.HolomorphicMap (a.bettiSpace h) S where
  toFun := D.projection
  holomorphic x := by
    have hd := ChernConnection.mfderiv_real_of_holomorphic (D.projection.holomorphic x)
    apply (a.bettiAtlas h).holomorphicAt_from S D.projection x hd.mdifferentiableAt
    intro v
    rw [hd.mfderiv]
    exact (a.descend x).totalA_projects v

theorem bettiProjection_surjective : Function.Surjective (a.bettiProjection h) := D.surj

def bettiSection (σ : S.carrier → D.total.carrier) : S.carrier → (a.bettiSpace h).carrier := σ

def HorizontalNear (x : D.total.carrier) (σ : S.carrier → D.total.carrier) : Prop :=
  σ (D.projection x) = x ∧
    ∀ᶠ s in 𝓝 (D.projection x), D.projection (σ s) = s ∧ ContMDiffAt IB IX ∞ σ s ∧
      ∀ μ : S.model, mfderiv IB IX σ s μ = (a.descend (σ s)).gm.val μ

theorem horizontal_holomorphic {x : D.total.carrier} {σ : S.carrier → D.total.carrier}
    (hs : a.HorizontalNear x σ) :
    ∀ᶠ s in 𝓝 (D.projection x), MDifferentiableAt JB JA (a.bettiSection h σ) s := by
  filter_upwards [hs.2] with s hσ
  apply (a.bettiAtlas h).holomorphicAt_to S σ s (hσ.2.1.mdifferentiableAt (by simp))
  intro μ
  rw [hσ.2.2,hσ.2.2]
  exact ((a.descend (σ s)).totalA_gm μ).symm

/-- The germ is unique among all smooth horizontal sections. Holomorphicity
for the new complex structure follows from the horizontal condition. -/
theorem existsUnique_holomorphic_horizontal (x : D.total.carrier) :
    ∃! g : Germ (𝓝 (D.projection x)) (a.bettiSpace h).carrier,
      ∃ σ : S.carrier → D.total.carrier, g = a.bettiSection h σ ∧ a.HorizontalNear x σ ∧
        ∀ᶠ s in 𝓝 (D.projection x), MDifferentiableAt JB JA (a.bettiSection h σ) s := by
  obtain ⟨σ,hσ,dσ⟩ := a.exists_horizontal_section (a.locallyMarked h) x
  have hs : a.HorizontalNear x σ := ⟨hσ,dσ⟩
  refine ⟨a.bettiSection h σ,⟨σ,rfl,hs,a.horizontal_holomorphic h hs⟩,?_⟩
  rintro g ⟨τ,rfl,ht,_⟩
  exact (a.horizontal_section_unique (a.locallyMarked h) ht.1 hσ ht.2 dσ).germ_eq

def leaf (x : D.total.carrier) : S.carrier → D.total.carrier :=
  (a.exists_horizontal_section (a.locallyMarked h) x).choose

theorem leaf_horizontal (x : D.total.carrier) : a.HorizontalNear x (a.leaf h x) :=
  (a.exists_horizontal_section (a.locallyMarked h) x).choose_spec

/-- The complex splitting on the Betti manifold is the derivative of
a horizontal leaf. -/
def bettiLift (x : D.total.carrier) :
    TangentSequence.HorizontalLift (E := (a.bettiSpace h).model) (B := S.model)
      (a.bettiProjection h) (show (a.bettiSpace h).carrier from x) := by
  let σ := a.bettiSection h (a.leaf h x)
  have hp := a.leaf_horizontal h x
  have hd : MDifferentiableAt JB JA σ (D.projection x) :=
    (a.horizontal_holomorphic h hp).self_of_nhds
  have he : σ (D.projection x) = x := hp.1
  have hπ : a.bettiProjection h ∘ σ =ᶠ[𝓝 (D.projection x)] id := hp.2.mono fun _ l => l.1
  refine ⟨(mfderiv JB JA σ (D.projection x)).toLinearMap,fun μ => ?_⟩
  have eq := mfderiv_comp_apply_of_eq (D.projection x)
    ((a.bettiProjection h).holomorphic x) hd he μ
  rw [hπ.mfderiv_eq (I := JB) (I' := JB),mfderiv_id] at eq
  exact eq.symm

theorem bettiLift_of_section {x : D.total.carrier} {σ : S.carrier → D.total.carrier}
    (hs : a.HorizontalNear x σ) (μ : S.model) :
    (a.bettiLift h x).val μ = mfderiv JB JA (a.bettiSection h σ) (D.projection x) μ := by
  have hp := a.leaf_horizontal h x
  have eq : a.bettiSection h (a.leaf h x) =ᶠ[𝓝 (D.projection x)] a.bettiSection h σ :=
    a.horizontal_section_unique (a.locallyMarked h) hp.1 hs.1 hp.2 hs.2
  exact DFunLike.congr_fun (eq.mfderiv_eq (I := JB) (I' := JA)) μ

theorem betti_submersion (x : (a.bettiSpace h).carrier) :
    Function.Surjective (mfderiv JA JB (a.bettiProjection h) x) :=
  fun μ => ⟨(a.bettiLift h x).val μ,(a.bettiLift h x).property μ⟩

end NonlinearHodge.PaperGeometry.SemisimpleEnergy.VariationAtlas
