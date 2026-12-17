import ComplexFiberBundle.Cohomology.Dolbeault.AnalyticResolution
import ComplexFiberBundle.Cohomology.Sheaves.SheafLocalLifts
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-! # Gluing lifts of global sections using their overlap differences

For an extension of abelian sheaves, the differences between local lifts
are sections of its kernel. If the resulting Čech cocycle is a coboundary,
subtracting its primitive gives compatible sections of the middle sheaf.
-/

noncomputable section

open CategoryTheory TopologicalSpace Opposite

namespace NonlinearHodge.PaperGeometry.GlueLocalLifts

open CoverDolbeault AnalyticResolution

universe u

variable {X : TopCat.{u}}

private abbrev sec (M : TopCat.Sheaf AddCommGrpCat.{u} X) (V : Opens X) := M.obj.obj (op V)

private abbrev res (M : TopCat.Sheaf AddCommGrpCat.{u} X) {V U : Opens X} (i : V ≤ U) :=
  M.obj.map (homOfLE i).op

private theorem res_res (M : TopCat.Sheaf AddCommGrpCat.{u} X) {W V U : Opens X} (j : W ≤ V) (i : V ≤ U)
    (a : sec M U) : res M j (res M i a) = res M (j.trans i) a := by
  rw [← ConcreteCategory.comp_apply, ← M.obj.map_comp]
  rfl

private theorem natural {M N : TopCat.Sheaf AddCommGrpCat.{u} X} (g : M ⟶ N) {V U : Opens X}
    (i : V ≤ U) (a : sec M U) :
    g.hom.app (op V) (res M i a) = res N i (g.hom.app (op U) a) := by
  exact ConcreteCategory.congr_hom (g.hom.naturality (homOfLE i).op) a

variable {F : X → Type u} [∀ x, AddCommGroup (F x)] [∀ x, Module ℂ (F x)]
  (P : Forms F) (loc : Local P) {M N : TopCat.Sheaf AddCommGrpCat.{u} X}

private abbrev coeff := (regularSheaf P loc).sheaf

private theorem map_restrict (f : coeff P loc ⟶ M) {V U : Opens X}
    (i : V ≤ U) (a : Section P U) :
    f.hom.app (op V) (restrict P i a) = res M i (f.hom.app (op U) a) :=
  natural f i a

/-- Compatible local lifts produced by correcting an overlap coboundary
glue to a lift of the original global section. -/
theorem lift_of_differences {ι : Type u} (U : OpenCover X ι)
    (f : (regularSheaf P loc).sheaf ⟶ M) (g : M ⟶ N) (w : f ≫ g = 0)
    (t : N.obj.obj (op ⊤)) (b : ∀ i, M.obj.obj (op (U.U i)))
    (hb : ∀ i, g.hom.app _ (b i) = res N le_top t)
    (a : C0 P U) (ha : ∀ i j,
      f.hom.app _ (delta0 P U a i j) =
      res M inf_le_right (b j) - res M inf_le_left (b i)) :
    ∃ s : M.obj.obj (op ⊤), g.hom.app _ s = t := by
  let b' (i : ι) := b i - f.hom.app _ (a i)
  have hcompat : TopCat.Presheaf.IsCompatible M.obj U.U b' := by
    intro i j
    have h := ha i j
    change f.hom.app _ (restrict P inf_le_right (a j) - restrict P inf_le_left (a i)) = _ at h
    erw [map_sub] at h
    rw [map_restrict P loc f inf_le_right (a j), map_restrict P loc f inf_le_left (a i)] at h
    change res M inf_le_left (b i - _) = res M inf_le_right (b j - _)
    rw [map_sub, map_sub]
    rw [sub_eq_iff_eq_add.mp h]
    abel
  have hcover : (⊤ : Opens X) ≤ iSup U.U := by
    intro x _
    exact Opens.mem_iSup.mpr (U.covers x)
  obtain ⟨s, hs, -⟩ := M.existsUnique_gluing' U.U ⊤ (fun _ => homOfLE le_top)
    hcover b' hcompat
  refine ⟨s, N.eq_of_locally_eq' U.U ⊤ (fun _ => homOfLE le_top) hcover _ _ ?_⟩
  intro i
  change res N le_top (g.hom.app _ s) = _
  rw [← natural, hs]
  dsimp only [b']
  have hz : g.hom.app _ (f.hom.app _ (a i)) = 0 :=
    congrArg (fun k : (regularSheaf P loc).sheaf ⟶ N => k.hom.app (op (U.U i)) (a i)) w
  rw [map_sub, hz, sub_zero, hb]

/-- Lift a section from a cover when all coefficient cocycles on that cover
are coboundaries. Only injectivity and existence of kernel preimages on opens
are used. -/
theorem lift_of_coboundaries {ι : Type u} (U : OpenCover X ι)
    (f : (regularSheaf P loc).sheaf ⟶ M) (g : M ⟶ N) (w : f ≫ g = 0)
    (inj : ∀ V : Opens X, Function.Injective (f.hom.app (op V)))
    (exactOnOpens : ∀ (V : Opens X) (s : M.obj.obj (op V)), g.hom.app _ s = 0 →
      ∃ q : Section P V, f.hom.app _ q = s)
    (t : N.obj.obj (op ⊤)) (b : ∀ i, M.obj.obj (op (U.U i)))
    (hb : ∀ i, g.hom.app _ (b i) = res N le_top t)
    (solve : ∀ c : C1 P U, delta1 P U c = 0 → ∃ a : C0 P U, delta0 P U a = c) :
    ∃ s : M.obj.obj (op ⊤), g.hom.app _ s = t := by
  classical
  let d (i j : ι) : sec M (U.U i ⊓ U.U j) :=
    res M inf_le_right (b j) - res M inf_le_left (b i)
  have hd (i j : ι) : g.hom.app _ (d i j) = 0 := by
    dsimp only [d]
    rw [map_sub, natural, natural, hb, hb, res_res, res_res, sub_self]
  choose c hc using fun i j => exactOnOpens _ (d i j) (hd i j)
  have hcyc : delta1 P U c = 0 := by
    funext i j k
    apply inj ((U.U i ⊓ U.U j) ⊓ U.U k)
    change f.hom.app _ (restrict P _ (c j k) - restrict P _ (c i k) +
      restrict P _ (c i j)) = f.hom.app _ 0
    erw [map_add, map_sub, map_zero]
    rw [map_restrict P loc f (le_inf (inf_le_left.trans inf_le_right) inf_le_right) (c j k),
      map_restrict P loc f (le_inf (inf_le_left.trans inf_le_left) inf_le_right) (c i k),
      map_restrict P loc f inf_le_left (c i j), hc, hc, hc]
    dsimp only [d]
    simp only [map_sub, res_res]
    abel
  obtain ⟨a, ha⟩ := solve c hcyc
  exact lift_of_differences P loc U f g w t b hb a (fun i j => by rw [ha]; exact hc i j)

/-- When coefficient cocycles can be solved on every cover indexed by points,
taking global sections preserves surjectivity in any extension by these
coefficients. The open neighborhoods and lifts are obtained from the sheaf
epimorphism. -/
theorem surjective_of_coboundaries
    (f : (regularSheaf P loc).sheaf ⟶ M) (g : M ⟶ N) (w : f ≫ g = 0)
    (h : (ShortComplex.mk f g w).ShortExact)
    (solve : ∀ (U : OpenCover X X) (c : C1 P U),
      delta1 P U c = 0 → ∃ a : C0 P U, delta0 P U a = c) :
    Function.Surjective (g.hom.app (op ⊤)) := by
  classical
  intro t
  have liftAt (x : X) := SheafLocalLifts.exists_local_lift h ⊤ t ⟨x, trivial⟩
  choose V incl hx b hb using liftAt
  let U : OpenCover X X := ⟨V, fun x => ⟨x, hx x⟩⟩
  exact lift_of_coboundaries P loc U f g w
    (SheafLocalLifts.injective_app h)
    (fun V s hs => (SheafLocalLifts.existsUnique_preimage h V s hs).exists)
    t b hb (solve U)

end NonlinearHodge.PaperGeometry.GlueLocalLifts
