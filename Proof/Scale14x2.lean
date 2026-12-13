import Scale14x1
namespace RecordPacking.Thin
open Finset Short Short.Fixed.Frontier
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000

theorem stripe14_1378 : Region roster14 14 1378 2 := by
  apply twig (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem stripe14_13795 : Region roster14 14 13795 3 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe14_13797 : Region roster14 14 13797 3 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe14_137997 : Region roster14 14 137997 4 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe14_1379997 : Region roster14 14 1379997 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe14_1379999 : Region roster14 14 1379999 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe14_137999 : Region roster14 14 137999 4 := by
  apply twig (by decide) (by decide) (by decide) [1379997,1379999] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl
  · exact stripe14_1379997
  · exact stripe14_1379999

theorem stripe14_13799 : Region roster14 14 13799 3 := by
  apply twig (by decide) (by decide) (by decide) [137997,137999] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl
  · exact stripe14_137997
  · exact stripe14_137999

theorem stripe14_1379 : Region roster14 14 1379 2 := by
  apply twig (by decide) (by decide) (by decide) [13795,13797,13799] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact stripe14_13795
  · exact stripe14_13797
  · exact stripe14_13799

theorem stripe14_137 : Region roster14 14 137 1 := by
  apply twig (by decide) (by decide) (by decide) [1371,1373,1375,1376,1377,1378,1379] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact stripe14_1371
  · exact stripe14_1373
  · exact stripe14_1375
  · exact stripe14_1376
  · exact stripe14_1377
  · exact stripe14_1378
  · exact stripe14_1379

theorem stripe14_1385 : Region roster14 14 1385 2 := by
  apply twig (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem stripe14_1387 : Region roster14 14 1387 2 := by
  apply twig (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem stripe14_1388 : Region roster14 14 1388 2 := by
  apply twig (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem stripe14_1389 : Region roster14 14 1389 2 := by
  apply twig (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem stripe14_138 : Region roster14 14 138 1 := by
  apply twig (by decide) (by decide) (by decide) [1385,1387,1388,1389] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact stripe14_1385
  · exact stripe14_1387
  · exact stripe14_1388
  · exact stripe14_1389

theorem stripe14_13919 : Region roster14 14 13919 3 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe14_1391 : Region roster14 14 1391 2 := by
  apply twig (by decide) (by decide) (by decide) [13919] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe14_13919

theorem stripe14_1393 : Region roster14 14 1393 2 := by
  apply twig (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

theorem stripe14_1394 : Region roster14 14 1394 2 := by
  apply twig (by decide) (by decide) (by decide) [] (by decide +kernel)
  intro u hu
  simp at hu

#print axioms stripe14_1394
end RecordPacking.Thin
